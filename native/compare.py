"""Compare the reference library with the built Rust crate, independently of the Lean translation."""

import base64
import ctypes as c
import json
import os
import subprocess
import sys
from pathlib import Path

CORE_COUNT = 368
ELEMENTS_COUNT = 471

LEGACY_SCALARS = {"verify", "eq_1"} | {
    f"{op}_{width}"
    for op in ("eq", "lt", "le", "min", "max", "add", "subtract", "div_mod")
    for width in (8, 16, 32, 64)
}

EXPECTED_FAILABLE = {
    "verify",
    *(f"sha_256_ctx_8_add_{1 << k}" for k in range(10)),
    "sha_256_ctx_8_add_buffer_511",
    "sha_256_ctx_8_finalize",
    "scale",
    "linear_combination_1",
    "linear_verify_1",
    "point_verify_1",
    "bip_0340_verify",
    "check_sig_verify",
    "outpoint_hash",
    "asset_amount_hash",
    "nonce_hash",
    "annex_hash",
    "build_taptweak",
    "check_lock_height",
    "check_lock_time",
    "broken_do_not_use_check_lock_distance",
    "broken_do_not_use_check_lock_duration",
}

UNREACHABLE_FAILURE_REASONS = {
    "hash_to_curve": "failure requires SHA-256 output >= secp256k1 field prime (~2^-223)",
    **{
        name: "C ix >= numInputs branch violates build_txEnv precondition and is rejected at ElementsCache::run in Rust"
        for name in (
            "current_pegin",
            "current_prev_outpoint",
            "current_asset",
            "current_amount",
            "current_script_hash",
            "current_sequence",
            "current_annex_hash",
            "current_script_sig_hash",
            "current_reissuance_blinding",
            "current_new_issuance_contract",
            "current_reissuance_entropy",
            "current_issuance_asset_amount",
            "current_issuance_token_amount",
            "current_issuance_asset_proof",
            "current_issuance_token_proof",
        )
    },
}


def library(path):
    lib = c.CDLL(str(path))
    lib.program_root.argtypes = [c.c_char_p, c.c_size_t, c.c_void_p]
    lib.program_root.restype = c.c_int
    lib.decode.argtypes = [
        c.c_char_p,
        c.c_uint,
        c.c_void_p,
        c.POINTER(c.c_uint),
        c.POINTER(c.c_uint),
        c.POINTER(c.c_uint),
    ]
    lib.decode.restype = c.c_void_p
    lib.make_env.argtypes = [c.c_char_p, c.c_size_t]
    lib.make_env.restype = c.c_void_p
    lib.free_env.argtypes = [c.c_void_p]
    lib.free_env.restype = None
    lib.run_jet.argtypes = [c.c_void_p, c.c_void_p, c.c_uint, c.c_uint, c.c_char_p, c.c_void_p]
    lib.run_jet.restype = c.c_int
    return lib


def check_catalog_coverage(codes, jets, stats, suite_counts):
    if len(codes) != ELEMENTS_COUNT or len(jets) != ELEMENTS_COUNT:
        raise ValueError(f"incomplete catalog: {len(codes)} codes, {len(jets)} jets")

    untested = sorted(n for n in jets if stats[n]["ok"] + stats[n]["reject"] == 0)
    if untested:
        raise ValueError(f"untested jets ({len(untested)}): {untested[:10]}")

    always_failing = sorted(n for n in jets if stats[n]["ok"] == 0)
    if always_failing:
        raise ValueError(f"always-failing jets ({len(always_failing)}): {always_failing[:10]}")

    legacy_jets = {n for n, st in stats.items() if st["suite"] == "legacy"}
    legacy_runs = suite_counts["legacy"]["ok"] + suite_counts["legacy"]["reject"]
    if legacy_jets != LEGACY_SCALARS or legacy_runs != 7222 or suite_counts["legacy"]["reject"] != 1:
        raise ValueError(
            f"legacy 34-jet check drifted: {len(legacy_jets)} jets, {legacy_runs} runs, "
            f"{suite_counts['legacy']['reject']} rejections"
        )

    rejected_jets = {n for n, st in stats.items() if st["reject"] > 0}
    if rejected_jets != EXPECTED_FAILABLE:
        missing = sorted(EXPECTED_FAILABLE - rejected_jets)
        extra = sorted(rejected_jets - EXPECTED_FAILABLE)
        raise ValueError(f"failable jet coverage mismatch: missing={missing}, extra={extra}")


def write_report(path, envs, jets, stats, suite_counts):
    payload = {
        "total_jets": len(jets),
        "core_jets": sum(1 for meta in jets.values() if meta["id"] < CORE_COUNT),
        "elements_jets": sum(1 for meta in jets.values() if meta["id"] >= CORE_COUNT),
        "unsupported_jets": [],
        "always_failing_jets": [],
        "failable_jets_verified_both": sorted(EXPECTED_FAILABLE),
        "unreachable_failure_branches": UNREACHABLE_FAILURE_REASONS,
        "environments": [name for _, (name, _) in sorted(envs.items())],
        "suites": suite_counts,
        "jets": {
            name: {**jets[name], **stats[name]}
            for name in sorted(jets, key=lambda n: jets[n]["id"])
        },
    }
    Path(path).write_text(json.dumps(payload, indent=2) + "\n")


def run_one(lib, current, envs, env_tok, data_tok, expected):
    name, fn, in_bits, out_bits = current
    handle = None if env_tok == "-" else envs[int(env_tok)][1]
    in_bytes = b"" if data_tok == "-" else bytes.fromhex(data_tok)
    if len(in_bytes) != (in_bits + 7) // 8:
        raise ValueError(f"{name} input length mismatch for {in_bits} bits")

    out_len = (out_bits + 7) // 8
    out_buf = c.create_string_buffer(out_len) if out_len else None
    written = lib.run_jet(
        fn,
        handle,
        in_bits,
        out_bits,
        in_bytes if in_bytes else None,
        out_buf,
    )
    if written == -2:
        raise ValueError(f"{name} hit C frame buffer bounds")

    if written == -1:
        actual = "reject"
    else:
        if written != out_bits:
            raise ValueError(f"{name}({data_tok}) wrote {written} bits in C, expected {out_bits}")
        raw = out_buf.raw if out_buf is not None else b""
        if out_bits % 8 != 0:
            unused = (1 << (8 - out_bits % 8)) - 1
            if raw[-1] & unused:
                raise ValueError(f"{name}({data_tok}) dirtied trailing bits in C")
        actual = "ok:" + raw.hex()

    if actual != expected:
        raise ValueError(
            f"{name}({data_tok}, env={env_tok}) gave {actual} ({written} bits) "
            f"in C, Rust gave {expected}"
        )
    return "reject" if written == -1 else "ok"


def compare_catalog(lib, rust):
    envs = {}
    codes = set()
    jets = {}
    stats = {}
    suite_counts = {s: {"ok": 0, "reject": 0} for s in ("legacy", "core", "elements")}
    current = None

    try:
        for row in subprocess.check_output([rust], text=True).splitlines():
            match row.split():
                case ["env", idx_str, env_name, blob_hex]:
                    idx = int(idx_str)
                    blob = bytes.fromhex(blob_hex)
                    handle = lib.make_env(blob, len(blob))
                    if not handle:
                        raise ValueError(f"failed to construct C env {idx} ({env_name})")
                    envs[idx] = (env_name, handle)
                case ["jet", id_str, name, bits, code, root, cost, in_b, out_b]:
                    digest = c.create_string_buffer(32)
                    price = c.c_uint()
                    c_in = c.c_uint()
                    c_out = c.c_uint()
                    fn = lib.decode(
                        bytes.fromhex(code),
                        int(bits),
                        digest,
                        c.byref(price),
                        c.byref(c_in),
                        c.byref(c_out),
                    )
                    symbol = c.cast(lib["simplicity_" + name], c.c_void_p).value
                    if not fn or fn != symbol:
                        raise ValueError(f"unexpected C dispatch for {name}")
                    in_bits, out_bits = int(in_b), int(out_b)
                    actual_meta = (digest.raw.hex(), price.value, c_in.value, c_out.value)
                    expected_meta = (root, int(cost), in_bits, out_bits)
                    if actual_meta != expected_meta:
                        raise ValueError(
                            f"{name} metadata mismatch: C={actual_meta}, Rust={expected_meta}"
                        )
                    codes.add((bits, code))
                    jets[name] = {"id": int(id_str), "in_bits": in_bits, "out_bits": out_bits}
                    stats[name] = {"suite": None, "ok": 0, "reject": 0}
                    current = (name, fn, in_bits, out_bits)
                case ["run", suite, env_tok, data_tok, expected]:
                    if current is None:
                        raise ValueError("execution before the first jet code")
                    if suite not in suite_counts:
                        raise ValueError(f"unknown suite {suite}")
                    kind = run_one(lib, current, envs, env_tok, data_tok, expected)
                    name = current[0]
                    stats[name]["suite"] = suite
                    stats[name][kind] += 1
                    suite_counts[suite][kind] += 1
                case _:
                    raise ValueError(row)

        check_catalog_coverage(codes, jets, stats, suite_counts)

        report_path = os.environ.get("JET_REPORT_PATH")
        if report_path:
            write_report(report_path, envs, jets, stats, suite_counts)
    finally:
        for _, handle in envs.values():
            lib.free_env(handle)

    total_ok = sum(s["ok"] for s in suite_counts.values())
    total_reject = sum(s["reject"] for s in suite_counts.values())
    legacy_runs = suite_counts["legacy"]["ok"] + suite_counts["legacy"]["reject"]
    print(f"{len(codes)} Elements codes, roots, costs and bit widths matched")
    print(
        f"{legacy_runs} legacy executions matched across {len(LEGACY_SCALARS)} jets "
        f"({suite_counts['legacy']['ok']} ok, {suite_counts['legacy']['reject']} reject)"
    )
    print(
        f"{total_ok + total_reject} total executions matched across all {len(jets)} Elements jets "
        f"(368 Core + 103 Elements, {total_ok} ok, {total_reject} reject, "
        f"{len(EXPECTED_FAILABLE)} failable jets verified on both ok and reject, "
        f"0 unsupported, 0 always-failing)"
    )


def compare_program(lib, rust, name, data):
    root = c.create_string_buffer(32)
    status = lib.program_root(data, len(data), root)
    expected = subprocess.check_output([rust, "cmr"], input=data).decode().strip()
    if status != 0 or root.raw.hex() != expected:
        raise ValueError(f"program mismatch for {name}, C status {status}")
    print(f"{name}  {expected}")


if __name__ == "__main__":
    directory = Path(sys.argv[1]).resolve()
    lib = library(directory / "reference.so")
    rust = directory / "vectors"
    compare_catalog(lib, rust)
    compare_program(lib, rust, "identity", b"\x20")
    for arg in sys.argv[2:]:
        path = Path(arg)
        data = base64.b64decode(b"".join(path.read_bytes().split()), validate=True)
        compare_program(lib, rust, path.parent.name, data)
