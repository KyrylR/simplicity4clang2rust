"""Lift eval.c's forward resource recurrence, budget decision and branch coverage tests."""

import json
import subprocess
import sys
from pathlib import Path

from clang_ast import body, check_type, expr, read, require, switch

NODE = ("at", "dag", "i")
TAG = ("tag", NODE)
LAST = ("-", "len", 1)
OUTPUTS = ["cellsBound", "UWORDBound", "frameBound", "costBound"]
FIELDS = {"extraCellsBound": "cells", "extraUWORDBound": "uwords", "extraFrameBound": "frames"}
ERRORS = {
    "SIMPLICITY_ERR_EXEC_MEMORY": "some .execMemory",
    "SIMPLICITY_ERR_EXEC_BUDGET": "some .execBudget",
    "SIMPLICITY_ERR_OVERWEIGHT": "some .overweight",
    "SIMPLICITY_NO_ERROR": "none",
}


def constants(directory):
    """Keep the macro tree as well as its value so a different divisor cannot pass as UWORD_BIT."""
    probe = """
    #include "uword.h"
    #include "limitations.h"
    enum { width = UWORD_BIT, count = DAG_LEN_MAX, budget = BUDGET_MAX };
    """
    cmd = ["clang", "-std=c11", "-Iinclude", "-fsyntax-only", "-Xclang", "-ast-dump=json", "-x", "c", "-"]
    unit = json.loads(subprocess.check_output(cmd, cwd=directory, input=probe.encode()))
    width, count, budget = unit["inner"][-1]["inner"]
    size = width["inner"][0]
    while size["kind"] == "ImplicitCastExpr":
        size, = size["inner"]
    require(size["kind"] == "ConstantExpr" and 0 < int(size["value"]) <= 64, "UWORD_BIT")
    return expr(size), expr(count["inner"][0]), expr(budget["inner"][0])


def loop_body(loop):
    init, unused, condition, increment, block = loop["inner"]
    require(loop["kind"] == "ForStmt" and not unused and expr(init) == ("let", "i", 0), "loop start")
    require(expr(condition) == ("<", "i", "len") and expr(increment) == ("++", "i"), "loop bounds")
    return block["inner"]


def child(index):
    return "at", ("child", NODE), index


def row(index, name):
    base = ("at", "bound", index)
    fields = {("cost", base): f"{name}.cost"}
    for field, label in FIELDS.items():
        for mode, suffix in enumerate(("off", "on")):
            fields[("at", (field, base), mode)] = f"{name}.{label}.{suffix}"
    return fields


def inputs(unit):
    """Check the type projections before representing them by their bit sizes."""
    left = ("at", "dag", child(0))
    right = ("at", "dag", child(1))
    widths = {
        "IDEN_A": (("sourceType", NODE), "x"),
        "COMP_B": (("sourceType", right), "y"),
        "DISCONNECT_W256A": (("sourceType", left), "x"),
        "DISCONNECT_BC": (("targetType", left), "y"),
        "DISCONNECT_B": (("at", ("typeArg", ("at", "type_dag", ("targetType", NODE))), 0), "b"),
    }
    target = ("bitSize", ("at", "type_dag", ("targetType", NODE)))
    names = {"JET": {("cost", NODE): "x"}, "WORD": {target: "x"}, "WITNESS": {target: "x"}}
    for name, (index, param) in widths.items():
        args = ["dag", "type_dag", "i"]
        require(expr(body(unit, name, args)[-1]) == ("return", index), name)
        projection = ("bitSize", ("at", "type_dag", ("call", name, *args)))
        names.setdefault(name.split("_")[0], {})[projection] = param
    return names


def condition(test, tag):
    match test:
        case ("==", label, subject) if subject == TAG:
            return tag == label
        case ("||", a, b):
            return condition(a, tag) or condition(b, tag)
        case _:
            raise ValueError(f"Unexpected tag test {test}")


def expression(tree, names, width, tag):
    def emit(t):
        return expression(t, names, width, tag)

    if tree in names:
        return names[tree]
    match tree:
        case int(n):
            return str(n)
        case "overhead":
            return "overhead.toNat"
        case ("if", test, yes, no):
            return emit(yes if condition(test, tag) else no)
        case ("call", "bounded_max", a, b):
            return f"(max {emit(a)} {emit(b)})"
        case ("call", "bounded_add", a, b):
            return f"(capped {emit(a)} {emit(b)})"
        case ("+", a, b):
            return f"(unsigned {emit(a)} {emit(b)})"
        case ("cast", "ubounded", ("+", ("/", a, d), ("!", ("!", ("%", b, m))))):
            require(a == b and d == m == width, "ROUND_UWORD")
            return f"(words {emit(a)} bits)"
        case _:
            raise ValueError(f"Unexpected resource expression {str(tree)[:120]}")


def assignments(commands, names, dest, width, tag=None):
    """Resolve chained assignments and reads of fields written earlier in the same row."""
    values = {}
    for command in commands:
        targets = []
        while isinstance(command, tuple) and command[0] == "=":
            _, target, command = command
            require(target in dest and target not in values, "unexpected write")
            targets.append(target)
        require(targets, "missing write")
        rhs = expression(command, names | values, width, tag)
        for target in targets:
            values[target] = rhs
    require(set(dest) == values.keys(), "incomplete row")
    return [values[key] for key in dest]


def rows(unit, loop, width):
    select, = loop_body(loop)
    cases = switch(select, TAG)
    widths = inputs(unit)
    children = row(child(0), "l") | row(child(1), "r")
    dest = tuple(row("i", "out"))
    grouped = {}
    for tag, commands in cases.items():
        names = children | widths.get(tag, {})
        cost, *space = assignments(commands, names, dest, width, tag)
        parts = [f"⟨{a}, {b}⟩" for a, b in zip(space[::2], space[1::2])]
        fields = ",\n       ".join([*parts, cost])
        grouped.setdefault(fields, []).append(tag)

    lines = ["inductive Tag where", "  | " + " | ".join(cases), "",
             "def step (bits : Nat) (tag : Tag) (l r : Bounds) (x y b : Nat) : Bounds :=",
             "  match tag with"]
    for fields, tags in grouped.items():
        labels = " | ".join(f".{name}" for name in tags)
        lines.extend([f"  | {labels} =>", f"      ⟨{fields}⟩"])
    return "\n".join(lines)


def totals(block, width):
    src, tgt, *writes = map(expr, block["inner"])
    root = ("at", "dag", LAST)
    require(src == ("let", "inputSize", ("bitSize", ("at", "type_dag", ("sourceType", root)))), "input")
    require(tgt == ("let", "outputSize", ("bitSize", ("at", "type_dag", ("targetType", root)))), "output")
    names = row(LAST, "root") | {"inputSize": "src", "outputSize": "tgt"}
    dest = [("*", name) for name in OUTPUTS]
    fields = ",\n   ".join(assignments(writes, names, dest, width))
    return f"def finish (bits src tgt : Nat) (root : Bounds) : Totals :=\n  ⟨{fields}⟩"


def decision(unit, result):
    caller = unit["simplicity_evalTCOExpression"]["inner"][-1]["inner"]
    name, var, call = expr(caller[8])
    fn, target, *args = call
    require((name, var, fn, target) == ("let", "result", "call", "simplicity_analyseBounds"), "caller")
    require(args[:4] == [("&", n) for n in OUTPUTS] and args[7:] == ["dag", "type_dag", "len"], "outputs")
    cells, lower, upper = args[4:7]
    require(lower == ("*", "minCost", 1000), "minimum conversion")
    require(upper == ("if", "budget", ("*", ("*", "budget"), 1000), 2**32 - 1), "budget conversion")
    require(list(map(expr, caller[9]["inner"])) == [
        ("!", ("call", "IS_OK", "result")), ("return", "result")], "early return")

    names = {("*", "cellsBound"): "total.cells", ("*", "costBound"): "total.cost",
             "maxCells": str(cells), "maxCost": "(hi * 1000)", "minCost": "(lo * 1000)"}
    lines = ["def check (total : Totals) (lo hi : Nat) : Option Rejection :="]
    ret, branch = expr(result)
    require(ret == "return", "decision")
    while isinstance(branch, tuple):
        kind, test, error, branch = branch
        op, lhs, rhs = test
        require(kind == "if" and op in ("<", "<="), "budget test")
        prefix = "if" if len(lines) == 1 else "else if"
        lines.append(f"  {prefix} {names[lhs]} {op} {names[rhs]} then {ERRORS[error]}")
    return "\n".join([*lines, f"  else {ERRORS[branch]}"])


def calls(node, name):
    if node["kind"] == "CallExpr" and expr(node["inner"][0]) == name:
        yield expr(node)[2:]
    for child in node.get("inner", []):
        yield from calls(child, name)


def elements(directory, maximum):
    """Check both budget conversions at the public entry point, including the pointer literal."""
    unit = read(directory, "elements/exec.c")
    entry = unit["simplicity_elements_execSimplicity"]
    check_type(entry, "bool (simplicity_err *, unsigned char *, const elementsTransaction *, uint_fast32_t, "
               "const elementsTapEnv *, const unsigned char *, int64_t, int64_t, const unsigned char *, "
               "const unsigned char *, size_t, const unsigned char *, size_t)")

    def clamp(param):
        return "if", ("<=", param, maximum), ("cast", "ubounded", param), maximum

    args, = calls(entry, "evalTCOProgram")
    require(args == ("dag", "type_dag", ("cast", "size_t", "dag_len"), clamp("minCost"),
                     ("&", ("literal", "ubounded", clamp("budget"))), ("&", "env")), "Elements budget")
    call, = calls(unit["evalTCOProgram"], "simplicity_evalTCOExpression")
    require(call[0] == ("cast", "flags_type", ("-", 1)) and
            call[3:] == ("dag", "type_dag", "len", "minCost", "budget", "env"), "program flags")
    return """def clipBudget (x : Nat) := if x ≤ maxBudget then x else maxBudget

def elementsCheck (total : Totals) (lo hi : Nat) :=
  check total (clipBudget lo) (clipBudget hi)"""


def visit_flags(unit):
    """Lift the execution bit and the flag selected by the input bit on a case call."""
    run = unit["runTCO"]
    check_type(run, "simplicity_err (evalState, call *, const dag_node *, type *, size_t, const txEnv *)")
    loop = run["inner"][-1]["inner"][-3]
    require(loop["kind"] == "WhileStmt" and expr(loop["inner"][0]) == ("<", "pc", "len"), "run loop")
    executed, tag, *_, select = loop["inner"][1]["inner"]
    require(expr(tag) == ("let", "tag", ("tag", ("at", "dag", "pc"))), "tag read")
    require(select["kind"] == "SwitchStmt" and expr(select["inner"][0]) == "tag", "dispatch")
    case, = (s for s in select["inner"][1]["inner"] if s["kind"] == "CaseStmt"
             and expr(s["inner"][0]) == "ASSERTL")
    for label in ("ASSERTL", "ASSERTR", "CASE"):
        require(case["kind"] == "CaseStmt" and expr(case["inner"][0]) == label, "branch tag")
        case = case["inner"][1]
    require(case["kind"] == "IfStmt" and expr(case["inner"][0]) == "calling", "case call")
    peek, choose, *_ = case["inner"][1]["inner"]
    require(expr(peek) == ("let", "bit", ("call", "peekBit", ("activeReadFrame", "state"))), "peek")
    test, yes, no = choose["inner"]
    require(choose["kind"] == "IfStmt" and expr(test) == "bit", "branch bit")

    def mask(statement):
        dest, value = map(expr, statement["inner"])
        require(statement["opcode"] == "|=" and dest == ("flags", ("at", "stack", "pc")), "mark")
        require(isinstance(value, int) and 0 <= value < 256, "flag byte")
        return value

    right, = yes["inner"]
    left, = no["inner"]
    return f"""def mark (prior : Nat) (branch : Option Bool) : Nat :=
  let active := prior ||| {mask(executed)}
  match branch with
  | none => active
  | some false => active ||| {mask(left)}
  | some true => active ||| {mask(right)}"""


def coverage(unit):
    signature = "simplicity_err (flags_type, const call *, const dag_node *, size_t)"
    *_, early, loop, done = body(unit, "antiDos", ["checks", "stack", "dag", "len"], signature=signature)
    success = ("return", "SIMPLICITY_NO_ERROR")
    require(expr(done) == success and list(map(expr, early["inner"])) == [("!", "checks"), success], "coverage")
    init, mask, test = loop_body(loop)
    decl, flag, value = expr(init)
    op, executed, branches = value
    require((decl, flag, op) == ("let", "test_flags", "|"), "flags")
    require(executed[:2] == ("if", ("!=", "HIDDEN", TAG)) and executed[3] == 0, "execution")
    require(branches[:2] == ("if", ("==", "CASE", TAG)) and branches[3] == 0, "case")
    require(mask["opcode"] == "&=" and list(map(expr, mask["inner"])) == [flag, "checks"], "checks")
    cond, fail = test["inner"]
    require(expr(cond) == ("!=", flag, ("&", flag, ("flags", ("at", "stack", "i")))), "mask")
    require(expr(fail["inner"][0]) == ("return", "SIMPLICITY_ERR_ANTIDOS"), "rejection")
    return f"""def covered (hiddenNode isCase : Bool) (checks flags : Nat) : Prop :=
  let need := (if hiddenNode then 0 else {executed[2]}) ||| (if isCase then {branches[2]} else 0)
  let requested := need &&& checks
  requested = requested &&& flags"""


def extract(directory):
    unit = read(directory, "eval.c")
    width, count, budget = constants(directory)
    args = OUTPUTS + ["maxCells", "minCost", "maxCost", "dag", "type_dag", "len"]
    signature = ("simplicity_err (ubounded *, ubounded *, ubounded *, ubounded *, ubounded, ubounded, "
                 "ubounded, const dag_node *, const type *, const size_t)")
    *prefix, allocation, loop, block, free, result = body(unit, "simplicity_analyseBounds", args,
                                                         signature=signature)
    require(len(prefix) == 6 and prefix[-1]["inner"][0]["name"] == "bound", "bounds storage")
    require(list(map(expr, allocation["inner"])) == [("!", "bound"), ("return", "SIMPLICITY_ERR_MALLOC")],
            "allocation failure")
    require(expr(free) == ("call", "free", "bound"), "release")
    return f"""-- Generated by extract_admission.py from eval.c and elements/exec.c. Do not edit by hand.
import BoundedC
import SimplicityCore.Spec.Admission

open Simplicity.Admission SimplicityCBounds

namespace ReferenceC.Resources

def maxNodes : Nat := {count}
def maxBudget : Nat := {budget}

def capped (a b : Nat) := min (a + b) 4294967295
def unsigned (a b : Nat) := (a + b) % 4294967296
def words (x bits : Nat) := x / bits + if x % bits = 0 then 0 else 1

{rows(unit, loop, width)}

{totals(block, width)}

{decision(unit, result)}

{elements(directory, budget)}

{visit_flags(unit)}

{coverage(unit)}

end ReferenceC.Resources"""


if __name__ == "__main__":
    print(extract(Path(sys.argv[1])))
