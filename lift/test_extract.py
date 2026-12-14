"""Exercise the C translation and keep semantic mutations for Lean to reject."""

import shutil
import sys
from pathlib import Path

import extract
import extract_admission
import extract_bounded
import extract_machine
import extract_roots
import extract_types
import extract_wire
import extract_witness

UNSUPPORTED = {
    "wide typedef": ("uint_least32_t", "uint64_t"),
    "wrong limit": ("#define UBOUNDED_MAX UINT32_MAX", "#define UBOUNDED_MAX 100U"),
    "signed sum": ("ubounded bounded_add(ubounded x, ubounded y)", "int bounded_add(int x, int y)"),
    "division": (": x + y;", ": x / y;"),
    "explicit cast": (": x + y;", ": (ubounded)x + y;"),
    "signed literal": (": x + y;", ": x + 1;"),
    "two pointers": ("bounded_inc(ubounded* x)", "bounded_inc(ubounded* x, ubounded* y)"),
    "pointer math": ("(*x)++;", "(*(x + 1U))++;"),
    "loop": ("if (*x", "while (*x"),
    "global": ("enum {", "extern ubounded g;\nenum {"),
    "function pointer": ("enum {", "ubounded (*f(void))(ubounded);\nenum {"),
}


def check_header(source, scratch):
    header = scratch / "bounded.h"
    original = (source / header.name).read_text()
    header.write_text(original)
    if extract_bounded.extract(scratch) != extract_bounded.extract(source):
        raise ValueError("bounded.h extraction depends on location")

    for name, (before, after) in UNSUPPORTED.items():
        if original.count(before) != 1:
            raise ValueError(f"missing or ambiguous replacement for {name}")
        header.write_text(original.replace(before, after))
        try:
            extract_bounded.extract(scratch)
        except ValueError:
            continue
        raise ValueError(f"unexpectedly accepted {name}")
    print(f"Rejected {len(UNSUPPORTED)} unsupported header variants")


def mutated(lift, directory, filename, before, after, count=1):
    path = directory / filename
    data = path.read_text()
    if before not in data:
        raise RuntimeError(f"missing mutation in {filename}: {before}")
    path.write_text(data.replace(before, after, count))
    try:
        return lift(directory)
    finally:
        path.write_text(data)


def check_rejections(variant):
    for lift, file, before, after, reason in [
        (extract.extract, "sha256.c", "uint32_t t1 =", "int32_t t1 =", "has type"),
        (extract.extract, "jets.c", "bool x = readBit", "int x = readBit", "has type"),
        (extract_machine.extract, "eval.c", "set_tco_flag(&stack[pc], false)",
         "set_tco_flag(&stack[pc], true)", "root mode"),
        (extract_machine.extract, "eval.c", "if (dag[pc].jet)", "if (!dag[pc].jet)", "jet dispatch"),
        (extract_machine.extract, "eval.c", "set_case_last_flag(&stack[pc], bit)",
         "set_case_last_flag(&stack[pc], !bit)", "branch memory"),
        (extract_machine.extract, "eval.c", "backward(state.activeReadFrame, type_dag[PROJ_A",
         "forward(state.activeReadFrame, type_dag[PROJ_A", "backward"),
        (extract_machine.extract, "eval.c", "pad( INJR == dag[pc].tag",
         "pad( INJL == dag[pc].tag", "injection padding"),
        (extract_roots.extract, "dag.c", "weight >> 32", "weight >> 31", "jet weight shift"),
        (extract_types.extract, "type.c", "typeArg[1]].skip", "typeArg[0]].skip", "skip selection"),
        (extract_admission.extract, "eval.c", "CASE == dag[i].tag ? CHECK_CASE",
         "PAIR == dag[i].tag ? CHECK_CASE", "Unsupported reference C form: case"),
        (extract_admission.extract, "eval.c", "bounded_add(overhead, dag[i].cost)",
         "bounded_add(overhead, type_dag[dag[i].targetType].bitSize)", "Unexpected resource expression"),
        (extract_admission.extract, "elements/exec.c", "budget <= BUDGET_MAX ?",
         "budget < BUDGET_MAX ?", "Elements budget"),
    ]:
        try:
            mutated(lift, variant, file, before, after, count=-1)
        except ValueError as error:
            if reason not in str(error):
                raise
        else:
            raise ValueError(f"accepted {after} in {file}")
    print("Rejected changes to local types, dispatch, skip targets, case guards, jet pricing and budget clipping")


def check_changes(source, scratch):
    variant = scratch / "changed"
    shutil.copytree(source, variant)
    check_rejections(variant)
    originals = {}
    for lift, file, before, after, expected, save in [
        (extract_machine.extract, "eval.c", "set_tco_flag(&stack[dag[pc].child[0]], false)",
         "set_tco_flag(&stack[dag[pc].child[0]], true)", "dispatch true s ;;; dispatch tail t", None),
        (extract_machine.extract, "eval.c", "set_tco_flag(&stack[dag[pc].child[1]], true)",
         "set_tco_flag(&stack[dag[pc].child[1]], false)", ".moveFrame ;;; dispatch false t", "MachineC"),
        (extract_wire.extract, "bitstream.c", "if (30 < n)", "if (29 < n)", "if 29 < n", "WireC"),
        (extract_witness.extract, "sha256.c", "448 <= len", "449 <= len", "if 449 ≤", "WitnessC"),
        (extract.extract, "sha256.c", "0x428a2f98U", "0x428a2f99U", "0x428a2f99#32", None),
        (extract.extract, "jets.c", "writeBit(dst, x <= y)", "writeBit(dst, x < y)",
         "def le {n : Nat} (x y : BitVec n) : Bool :=\n  decide (x.toNat < y.toNat)", None),
        (extract.extract, "dag.c", "dag[i].child[1]].cmr.s", "dag[i].child[0]].cmr.s",
         "block cmr_compIV l l", "ReferenceC"),
        (extract_types.extract, "type.c", "bounded_max(", "bounded_add(", "bounded_inc (bounded_add", None),
        (extract_types.extract, "type.c", "typeArg[1]].typeMerkleRoot", "typeArg[0]].typeMerkleRoot",
         "(root a) (root a)", None),
        (extract_roots.extract, "dag.c", "ihr[dag[i].child[1]]", "ihr[dag[i].child[0]]",
         "block imr_disconnectIV l.1 l.1", None),
        (extract_roots.extract, "dag.c", "analysis[dag[i].child[1]]", "analysis[dag[i].child[0]]",
         "amr_caseIV a b) c d) l.2 l.2", None),
        (extract_admission.extract, "eval.c", "*costBound <= minCost", "*costBound < minCost",
         "total.cost < (lo * 1000)", "AdmissionC"),
        (extract_admission.extract, "eval.c", "flags |= FLAG_CASE_RIGHT", "flags |= FLAG_CASE_LEFT",
         "some true => active ||| 32", None),
        (extract_admission.extract, "eval.c", "extraFrameBound[0] + 2", "extraFrameBound[1] + 2",
         "unsigned root.frames.on 2", None),
    ]:
        if lift not in originals:
            originals[lift] = lift(source)
        changed = mutated(lift, variant, file, before, after)
        if expected in originals[lift] or expected not in changed:
            raise ValueError(f"missed mutation in {file}: {after}")
        if save:
            (scratch / f"{save}.lean").write_text(changed + "\n")
    print("Detected changes to TCO, wire, witness, SHA, jet comparison, CMR, type width and root, IMR, AMR, cost, visits and frames")


if __name__ == "__main__":
    source, scratch = map(Path, sys.argv[1:])
    check_header(source, scratch)
    check_changes(source, scratch)
