"""Compare independent typed decoders, resource totals and whole-program decisions."""

import base64
import subprocess
import sys
from collections import Counter
from pathlib import Path


def run(command, data=b""):
    return subprocess.check_output(command, input=data)


def compare_program(c, rust, metadata, name, program, first):
    header, *reference = run([c, str(first)], metadata + program).decode().splitlines()
    length, width = header.split()
    witness = bytearray(int(length))
    if first:
        witness[0] = first
    actual = run([rust, "program", length, width], witness + program).decode().splitlines()
    if reference != actual:
        for i, (a, b) in enumerate(zip(reference, actual)):
            if a != b:
                raise ValueError(f"{name} row {i} with witness {first:#x}\nC {a}\nRust {b}")
        raise ValueError(f"{name} row count {len(reference)} vs {len(actual)}")

    outcomes = reference[-1].split()
    if len(outcomes) != 6 or outcomes[-1] != "cmr":
        raise ValueError(f"{name} incomplete spend comparison {outcomes}")
    return len(reference) - 2, outcomes, reference[-2]


def compare_boundary(c, rust, metadata, program, expected_cells):
    header, *_, totals, outcomes = run([c, "0"], metadata + program).decode().splitlines()
    length, width = header.split()
    if length != "0" or int(totals.split()[0]) != expected_cells or outcomes.split()[3] != "memory":
        raise ValueError(f"unexpected C width result {header}, {totals}, {outcomes}")
    actual = run([rust, "boundary", width], program).decode().strip()
    if actual != "Err(InvalidProgram)":
        raise ValueError(f"Rust width result changed to {actual}, review the recorded difference")
    print(f"Different rejection at {expected_cells} cells. C EXEC_MEMORY, Rust InvalidProgram (BitWidthOverflow).")


def compare(directory, paths):
    c, rust = directory / "c-spend", directory / "rust-spend"
    flags = run([rust, "coverage"])
    if len(flags) != 512 or run([c]) != flags + b"1" * 256:
        raise ValueError("different UNIT, CASE or HIDDEN coverage decisions")
    print("All 256 flag bytes matched on UNIT and CASE. C exempted every HIDDEN row.")

    metadata = run([rust, "metadata"])
    fixtures = dict(line.split() for line in run([rust, "fixtures"]).decode().splitlines())
    jets = {f"jet-{i}" for i in range(471)}
    if len(metadata) != 65 or not jets <= fixtures.keys():
        raise ValueError("missing environment or programs")

    for name, cells in [("width-limit", 2**31), ("width-clipped", 2**32 - 1)]:
        compare_boundary(c, rust, metadata, bytes.fromhex(fixtures.pop(name)), cells)

    cases = [(name, bytes.fromhex(code), 0) for name, code in fixtures.items()]
    for name in ("assert-left", "assert-right", "case", "jet-0"):
        cases.append((name, bytes.fromhex(fixtures[name]), 128))
    for path in paths:
        data = base64.b64decode(b"".join(path.read_bytes().split()), validate=True)
        cases.append((path.parent.name, data, 0))

    expected = {
        "identity": "ok", "disconnect": "ok", "constant": "ok", "exact-wu": "ok",
        "case": "coverage", "both-sides": "ok", "memory": "memory", "saturation": "budget",
        "assert-left": "ok", "assert-right": "assertion", "jet-0": "jet",
    }
    words = {f"word-{width}-{value}" for width in (1, 2, 4, 8) for value in range(2**width)}
    words.update(f"word-{2**i}" for i in range(4, 13))
    if fixtures.keys() != jets | words | expected.keys():
        raise ValueError("unexpected built-in corpus")

    results = Counter()
    jet_results = Counter()
    nodes = 0
    for name, program, first in cases:
        try:
            count, outcomes, totals = compare_program(c, rust, metadata, name, program, first)
        except subprocess.CalledProcessError as error:
            raise ValueError(f"{name} failed in {error.cmd}") from error
        if name in expected:
            want = expected[name]
            if first:
                want = {"assert-left": "assertion", "assert-right": "ok", "case": "coverage", "jet-0": "ok"}[name]
            if outcomes[0] != want:
                raise ValueError(f"{name} expected {want}, got {outcomes[0]}")
        if name == "exact-wu" and totals.split()[-1] != "1000":
            raise ValueError("missing exact 1 WU case")
        if name == "saturation" and totals.split()[-1] != "4294967295":
            raise ValueError("missing saturated cost case")
        nodes += count
        results.update(outcomes)
        if name in words:
            if outcomes[0] != "ok":
                raise ValueError(f"{name} failed at sufficient budget")
        elif name in jets and not first:
            jet_results.update(outcomes[:1])
        else:
            print(f"{name} first={first} nodes={count} cells/words/frames/cost={totals} result={outcomes[0]}")

    print(f"{len(words)} word programs matched, all values through 8 bits and samples through 4096 bits")
    print(f"{len(jets)} jet programs at sufficient budget, zero witness {dict(jet_results)}")
    print(f"{len(cases)} disclosures, {nodes} live rows, {sum(results.values())} spend decisions matched {dict(results)}")


if __name__ == "__main__":
    compare(Path(sys.argv[1]).resolve(), list(map(Path, sys.argv[2:])))
