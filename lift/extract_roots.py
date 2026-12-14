"""Lift both identity passes and the annotated hash rows from dag.c."""

import sys
from pathlib import Path

from clang_ast import body, expr, read, require, switch
from extract import EXCLUDED, NODE, initializer
from extract_admission import TAG, child, loop_body

IMR = ("at", "ihr", "i")
AMR = ("annotatedMerkleRoot", ("at", "analysis", "i"))
TYPE = "typeMerkleRoot"


def arg(index, side):
    return "at", ("typeArg", ("at", "type_dag", index)), side


def projections(unit):
    """Check dag.h's type selectors against the ports of each typed combinator."""
    src, tgt = ("sourceType", NODE), ("targetType", NODE)
    middle = "sourceType", ("at", "dag", child(1))
    pair = (src, arg(tgt, 0), arg(tgt, 1))
    ports = {
        "IDEN": (src,), "UNIT": (src,), "WITNESS": (src, tgt), "COMP": (src, middle, tgt),
        "PAIR": pair, "INJ": pair, "PROJ": (arg(src, 0), arg(src, 1), tgt),
        "CASE": (arg(arg(src, 0), 0), arg(arg(src, 0), 1), arg(src, 1), tgt),
        "DISCONNECT": (src, arg(tgt, 0), middle, arg(tgt, 1)),
    }
    aliases = {"ASSERTL": "CASE", "ASSERTR": "CASE", "INJL": "INJ", "INJR": "INJ",
               "TAKE": "PROJ", "DROP": "PROJ"}
    result = {}
    for prefix, indices in ports.items():
        names = {}
        for letter, index in zip("abcd", indices):
            key = f"{prefix}_{letter.upper()}"
            args = ["dag", "type_dag", "i"]
            require(expr(body(unit, key, args)[-1]) == ("return", index), key)
            names[("s", (TYPE, ("at", "type_dag", ("call", key, *args))))] = letter
        result[prefix] = names
    return result | {tag: result[prefix] for tag, prefix in aliases.items()}


def zero_buffer(statement):
    var, = statement["inner"]
    require((var["name"], var["type"]["qualType"]) == ("block", "uint32_t[16]"), "block")
    filler, first = var["inner"][0]["array_filler"]
    require(filler["kind"] == "ImplicitValueInitExpr" and expr(first) == 0, "block initialization")


def execute(commands, dest, iv, inputs):
    """Symbolically execute memcpy, witness hashing and compression in source order."""
    halves = [".zero", ".zero"]
    offset = 8
    value = iv
    for command in commands:
        positions = {"block": 0, ("+", "block", 8): 1, ("+", "block", "j"): offset // 8}
        match command:
            case ("=", "j", 0 | 8 as index):
                offset = index
            case ("=", target, name) if target == dest and name in {"identityIV", "hiddenIV"}:
                value = name
            case ("call", "memcpy", dst, src, ("sizeof", "uint32_t[8]")):
                halves[positions[dst]] = inputs[src]
            case ("call", "simplicity_sha256_bitstring", dst, ("&", ("compactValue", source))):
                require(source == NODE, "witness source")
                halves[positions[dst]] = "witness"
            case ("call", "simplicity_sha256_compression", target, "block"):
                require(target == ("s", dest), "compression destination")
                value = f"(block {value} {halves[0]} {halves[1]})"
            case _:
                raise ValueError(f"unmodeled hash instruction {command}")
    return value


def starting_values(unit, name):
    if name == "imrIV":
        stmt, = body(unit, name, ["tag"])
        require(expr(stmt) == ("return", ("if", ("==", "DISCONNECT", "tag"), "imr_disconnectIV",
                ("if", ("==", "WITNESS", "tag"), "imr_witnessIV", ("call", "cmrIV", "tag")))), name)
        return starting_values(unit, "cmrIV") | {"DISCONNECT": "imr_disconnectIV", "WITNESS": "imr_witnessIV"}

    choose, _ = body(unit, name, ["tag"])
    values = {}
    for tag, commands in switch(choose, "tag").items():
        if tag in EXCLUDED:
            require(not commands, tag)
        else:
            (ret, iv), = commands
            require(ret == "return", name)
            values[tag] = iv
    return values


def first_pass(unit, loop, dest, ports):
    buf, *cursor, assign, select = loop_body(loop)
    zero_buffer(buf)
    is_imr = dest == IMR
    require(list(map(expr, cursor)) == ([("let", "j", 8)] if is_imr else []), "initial offset")
    init = "imrIV" if is_imr else "amrIV"
    value = ("call", init, TAG)
    for tag in ("WORD", "JET", "HIDDEN"):
        value = "if", ("==", tag, TAG), ("cmr", NODE), value
    require(expr(assign) == ("=", dest, value), "initial root")
    cases = switch(select, TAG)
    ivs = starting_values(unit, init)
    require(cases.keys() == ivs.keys() | EXCLUDED and all(not cases[t] for t in EXCLUDED), "tag set")
    inputs = {}
    for i, name in enumerate(("l", "r")):
        inputs[("s", ("at", "ihr", child(i)))] = name + ".1"
        inputs[("s", ("annotatedMerkleRoot", ("at", "analysis", child(i))))] = name + ".2"
    return {tag: execute(cases[tag], dest, iv, ports[tag] | inputs) for tag, iv in ivs.items()}, ivs.values()


def final_pass(loop):
    buf, branch = loop_body(loop)
    zero_buffer(buf)
    op, test, hidden, live = expr(branch)
    require(op == "branch" and test == ("==", "HIDDEN", TAG), "hidden identity")
    inputs = {("s", IMR): "imr"}
    for field, name in [("sourceType", "a"), ("targetType", "b")]:
        inputs[("s", (TYPE, ("at", "type_dag", (field, NODE))))] = name
    return f"""def hidden (imr : Hash256) : Hash256 :=
  {execute(hidden[1:], IMR, "imr", inputs)}

def finalize (imr a b : Hash256) : Hash256 :=
  {execute(live[1:], IMR, "imr", inputs)}"""


def jet_wrapper(unit):
    init, buf, high, low, copy, compress, done = body(unit, "mkJetCMR", ["ih", "weight"],
                                                     signature="sha256_midstate (uint32_t *, uint_fast64_t)")
    zero_buffer(buf)
    require(expr(init) == ("let", "result", "jetIV") and expr(done) == ("return", "result"), "jet IV")
    lanes = ["0#32"] * 8
    for write in (high, low):
        op, dest, cast = expr(write)
        require(op == "=" and dest[:2] == ("at", "block") and cast[:2] == ("cast", "uint32_t"), "jet weight")
        shifts = {"weight": 0, (">>", "weight", 32): 32}
        require(cast[2] in shifts, "jet weight shift")
        shift = shifts[cast[2]]
        require(0 <= dest[2] < 8 and lanes[dest[2]] == "0#32", "weight index")
        lanes[dest[2]] = f"weight.extractLsb' {shift} 32"
    require(expr(copy) == ("call", "memcpy", ("&", ("at", "block", 8)), "ih", ("sizeof", "uint32_t[8]")),
            "jet identity")
    require(expr(compress) == ("call", "simplicity_sha256_compression", ("s", "result"), "block"), "jet")
    return f"""def jet (weight : BitVec 64) (identity : Hash256) : Hash256 :=
  block jetIV ⟨{", ".join(lanes)}⟩ identity"""


def word_wrapper(unit):
    """The input is the first pass's stack content, before the two identity compressions."""
    steps = body(unit, "simplicity_computeWordCMR", ["value", "n"],
                 signature="sha256_midstate (const bitstring *, size_t)")
    require(expr(steps[2]) == ("let", "ih", "identityIV"), "word IV")
    compress = ("call", "simplicity_sha256_compression", ("s", "ih"), "stack")

    def copy(offset, index):
        source = ("s", ("at", "word_type_root", index))
        return "call", "memcpy", ("&", ("at", "stack", offset)), source, ("sizeof", "uint32_t[8]")

    weight = ("<<", ("cast", "uint_fast64_t", 1), "n")
    require(list(map(expr, steps[-5:])) == [compress, copy(0, 0), copy(8, ("+", "n", 1)), compress,
            ("return", ("call", "mkJetCMR", ("s", "ih"), weight))], "word hash suffix")
    return """def word (n : Nat) (scribe unitTmr wordTmr : Hash256) : Hash256 :=
  jet (BitVec.ofNat 64 (2 ^ n)) (block (block identityIV .zero scribe) unitTmr wordTmr)"""


def extract(directory):
    unit = read(directory, "dag.c")
    ports = projections(unit)
    first, second = body(unit, "computeIdentityHashRoots", ["ihr", "dag", "type_dag", "len"],
                         signature="void (sha256_midstate *, const dag_node *, const type *, const uint_fast32_t)")
    amr_loop, = body(unit, "simplicity_computeAnnotatedMerkleRoot", ["analysis", "dag", "type_dag", "len"],
                     signature="void (analyses *, const dag_node *, const type *, uint_fast32_t)")
    imr, ivs = first_pass(unit, first, IMR, ports)
    amr, annotations = first_pass(unit, amr_loop, AMR, ports)
    names = {"identityIV", "hiddenIV", "jetIV", *annotations, *(v for v in ivs if not v.startswith("cmr_"))}
    lines = ["-- Generated by extract_roots.py from dag.c. Do not edit by hand.",
             "import ReferenceC", "", "open Simplicity", "", "namespace ReferenceC.Roots", ""]
    for iv in sorted(names):
        lines.extend([f"def {iv} : Hash256 :=\n  {initializer(unit, iv)}", ""])
    lines.extend([jet_wrapper(unit), "", word_wrapper(unit), "", final_pass(second), "", "abbrev Digests := Hash256 × Hash256", "",
                  "def combine (tag : Tag) (a b c d : Hash256) (l r : Digests) (witness : Hash256) : Digests :=",
                  "  match tag with"])
    for tag in imr:
        lines.extend([f"  | .{tag} =>", f"    ({imr[tag]},", f"     {amr[tag]})"])
    return "\n".join([*lines, "", "end ReferenceC.Roots"])


if __name__ == "__main__":
    print(extract(Path(sys.argv[1])))
