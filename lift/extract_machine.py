"""Recover the Core Bit Machine instruction schedules from eval.c's dispatch loop."""

import sys
from pathlib import Path

from clang_ast import expr, read, require, switch
from extract_admission import visit_flags
from extract_roots import projections

READ = ("activeReadFrame", "state")
WRITE = ("activeWriteFrame", "state")
HERE = ("at", "stack", "pc")
RETURN = ("return_to", HERE)
TAIL = ("call", "get_tco_flag", ("&", HERE))
RESUME = ("if", TAIL, RETURN, "pc")
RIGHT = ("==", "INJR", ("tag", ("at", "dag", "pc")))


def width(port):
    return "bitSize", ("at", "type_dag", ("call", port, "dag", "type_dag", "pc"))


def invoke(statements, index, continuation):
    """Read the child's mode and validate which instruction receives its return."""
    target = ("at", ("child", ("at", "dag", "pc")), index)
    frame = ("at", "stack", target)
    ret, flag, goto = map(expr, statements)
    require(ret == ("=", ("return_to", frame), continuation), "return address")
    require(flag[:3] == ("call", "set_tco_flag", ("&", frame)) and len(flag) == 4, "mode")
    require(goto == ("=", "pc", target), "child dispatch")
    return {0: "false", 1: "true", TAIL: "tail"}[flag[3]]


def on_call(statements):
    branch, = statements
    test, call, resume = branch["inner"]
    require(branch["kind"] == "IfStmt" and expr(test) == "calling", "entry or return")
    return call["inner"], resume["inner"]


def debug(statement):
    header = statement["range"]["begin"].get("spellingLoc", {}).get("file", "")
    require(statement["kind"] == "DoStmt" and header.endswith("simplicity_assert.h"), "debug assertion")


def sequential(statements, composition):
    before, after = on_call(statements)
    if composition:
        create, push, *before = before
        guard, copy, init, pop, advance, *after = after
        debug(guard)
        # Abstract the contiguous word move and frame-pointer updates as MOVE_FRAME.
        size = width("COMP_B")
        new = ("call", "initWriteFrame", size, ("edge", WRITE))
        require(expr(create) == ("=", ("*", ("-", WRITE, 1)), new) and expr(push) == ("--", WRITE), "push")
        distance = ("-", ("edge", ("+", WRITE, 1)), ("edge", WRITE))
        length = ("*", ("cast", "size_t", distance), ("sizeof", "uint_fast16_t"))
        require(expr(copy) == ("call", "memmove", ("edge", READ), ("edge", WRITE), length), "move")
        moved = ("call", "initReadFrame", size, ("edge", READ))
        require(expr(init) == ("=", ("*", ("+", READ, 1)), moved), "new read frame")
        require([expr(pop), expr(advance)] == [("++", WRITE), ("++", READ)], "advance")

    calling, *second = after
    require(expr(calling) == ("=", "calling", 1), "second call")
    left = invoke(before, 0, "pc")
    right = invoke(second, 1, RETURN)
    if composition:
        return f".newFrame (layout.width B) ;;; dispatch {left} s ;;; .moveFrame ;;; dispatch {right} t"
    return f"dispatch {left} s ;;; dispatch {right} t"


def shifted(statements, is_case):
    before, after = on_call(statements)
    fwd, *call = before
    bwd, ret = map(expr, after)
    index = 0
    entry = restore = width("PROJ_A")
    if is_case:
        # visit_flags checks the peek and the two history updates.
        _, _, fwd, addr, mode, save, goto = before
        call = [addr, mode, goto]
        index = "bit"
        require(expr(save) == ("call", "set_case_last_flag", ("&", HERE), index), "branch memory")

        def distance(bit):
            return "+", 1, ("call", "pad", bit, width("CASE_A"), width("CASE_B"))

        entry = distance(index)
        restore = distance(("call", "get_case_last_flag", ("&", HERE)))

    require(expr(fwd) == ("call", "forward", READ, entry), "forward")
    require(bwd == ("call", "backward", READ, restore) and ret == ("=", "pc", RETURN), "backward")
    mode = invoke(call, index, RESUME)
    if is_case:
        return (f".branch (shift tail (1 + layout.pad false A B) (dispatch {mode} s))\n"
                f"              (shift tail (1 + layout.pad true A B) (dispatch {mode} t))")
    return f"shift tail (layout.width A) (dispatch {mode} t)"


def leaves(cases):
    guard, drop, done, ret = cases["UNIT"]
    debug(guard)
    require(expr(drop) == ("branch", TAIL, ("block", ("--", READ))), "drop frame")
    require(expr(done) == ("=", "calling", 0) and expr(ret) == ("=", "pc", RETURN), "return")
    copy, *rest = cases["IDEN"]
    require(rest == cases["UNIT"], "identity fallthrough")
    require(expr(copy)[:3] == ("branch", ("==", "IDEN", "tag"),
            ("block", ("call", "simplicity_copyBits", WRITE, READ, width("IDEN_A")))), "identity copy")


def dispatch(unit):
    """Only the no-jet branch reaches the Core switch without changing the tag."""
    pc, ret, mode, entry, loop, assertion, done = unit["runTCO"]["inner"][-1]["inner"]
    require(expr(pc) == ("let", "pc", ("-", "len", 1)), "root index")
    require(expr(ret) == ("=", RETURN, "len"), "root sentinel")
    require(expr(mode) == ("call", "set_tco_flag", ("&", HERE), 0), "root mode")
    require(expr(entry) == ("let", "calling", 1), "initial call")
    require(assertion["range"]["begin"]["expansionLoc"]["file"] == "eval.c", "exit assertion")
    require(expr(done) == ("return", "SIMPLICITY_NO_ERROR"), "exit status")

    _, _, read, write, gate, select = loop["inner"][1]["inner"]
    debug(read)
    debug(write)
    jet = ("jet", ("at", "dag", "pc"))
    call = ("call", jet, WRITE, ("*", READ), "env")
    check = ("branch", ("!", call), ("return", "SIMPLICITY_ERR_EXEC_JET"))
    require(expr(gate) == ("branch", jet, ("block", check, ("=", "tag", "UNIT"))), "jet dispatch")
    return switch(select, "tag", lambda statement: statement)


def extract(directory):
    unit = read(directory, "eval.c")
    projections(unit)
    visit_flags(unit)
    cases = dispatch(unit)
    leaves(cases)
    guard, *child = cases["TAKE"]
    debug(guard)
    take = invoke(child, 0, RETURN)
    write, skip, *rest = cases["INJL"]
    require(rest == cases["TAKE"] and cases["INJL"] == cases["INJR"], "injection fallthrough")
    require(expr(write) == ("call", "writeBit", WRITE, RIGHT), "injection bit")
    require(expr(skip) == ("call", "skip", WRITE, ("call", "pad", RIGHT, width("INJ_B"), width("INJ_C"))),
            "injection padding")

    return f"""-- Generated by extract_machine.py from the Core dispatch in eval.c. Do not edit by hand.
import SimplicityCore.Spec.BitMachine
import SimplicityCore.Spec.Term

namespace ReferenceC.Machine

open Simplicity Simplicity.BitMachine

def shift (tail : Bool) (n : Nat) (p : Program) : Program :=
  if tail then .fwd n ;;; p else .fwd n ;;; p ;;; .bwd n

structure Layout where
  width : Ty → Nat
  pad : Bool → Ty → Ty → Nat

section
variable (layout : Layout)

def dispatch {{J : Ty → Ty → Type}} (tail : Bool) : {{A B : Ty}} → Term J A B → Program
  | A, _, .iden => if tail then .copy (layout.width A) ;;; .dropFrame else .copy (layout.width A)
  | _, _, .unit => if tail then .dropFrame else .nop
  | _, _, .comp (B := B) s t =>
      {sequential(cases['COMP'], True)}
  | _, _, .pair s t => {sequential(cases['PAIR'], False)}
  | _, .sum B C, .injl t => .write false ;;; .skip (layout.pad false B C) ;;; dispatch {take} t
  | _, .sum B C, .injr t => .write true ;;; .skip (layout.pad true B C) ;;; dispatch {take} t
  | .prod (.sum A B) _, _, .case s t =>
      {shifted(cases['CASE'], True)}
  | _, _, .take t => dispatch {take} t
  | .prod A _, _, .drop t => {shifted(cases['DROP'], False)}
  | _, _, _ => .abort

end

end ReferenceC.Machine"""


if __name__ == "__main__":
    print(extract(Path(sys.argv[1])))
