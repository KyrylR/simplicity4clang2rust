"""Lift the pinned bitstream.c byte reader, closing checks and positive-integer decoder.

Reads and naturals erase negative return codes and failed cursors. Closing preserves
both rejection categories. Assume valid objects, eight-bit bytes, 32-bit int and the
entry contracts in bitstream.h. The signed shifts use at most 30 suffix bits.
Fuse each bitstring helper with its sole integer caller, retaining the call graph, the
suffix limit and the bit operations. The mutable output is local to that caller.
"""

import sys
from pathlib import Path

from clang_ast import body, check_type, expr, read, require

OFFSET = ("offset", "stream")
BYTE = ("*", ("arr", "stream"))
EOF = ("branch", ("!", ("len", "stream")), ("return", "SIMPLICITY_ERR_BITSTREAM_EOF"))
RANGE = ("return", "SIMPLICITY_ERR_DATA_OUT_OF_RANGE")
BIT = ("call", "read1Bit", "stream")
READ = ("call", "simplicity_readNBits", "n", "stream")
OUT = ("*", "result")


def tree(node):
    args = node.get("inner", [])
    match node["kind"]:
        case "CompoundAssignOperator":
            return (node["opcode"], *map(expr, args))
        case "IfStmt" | "CompoundStmt" | "WhileStmt" as kind:
            tag = {"IfStmt": "branch", "CompoundStmt": "block", "WhileStmt": "while"}[kind]
            return (tag, *map(tree, args))
        case "ImplicitValueInitExpr":
            return 0
        case "DeclStmt":
            var, = args
            check_type(var, "int32_t")
            if not var.get("inner"):
                return "let", var["name"]
    return expr(node)


def bit_expr(x, offset):
    """Translate nonnegative bit arithmetic. Clang expands UCHAR_MAX differently across hosts."""
    if x == BYTE:
        return "b.toNat"
    if x == OFFSET:
        return offset
    if x in (255, ("+", ("*", 127, 2), 1)):
        return "255"
    if x == "n":
        return "n"
    if isinstance(x, int) and 0 <= x < 32:
        return str(x)
    require(isinstance(x, tuple) and len(x) == 3, f"bit expression {x}")
    op, a, b = x
    symbol = {"&": "&&&", "|": "|||", "<<": "<<<", ">>": ">>>", "-": "-"}[op]
    return f"({bit_expr(a, offset)} {symbol} {bit_expr(b, offset)})"


def reader(unit):
    assertion, init, loop, final, ret = body(unit, "simplicity_readNBits", ["n", "stream"],
                                              signature="int32_t (int, bitstream *)", local_type="uint32_t")

    # The host assert macro varies. Check its width precondition.
    def guard(node):
        return ((node.get("opcode") == "&&" and expr(node) == ("&&", ("<=", 0, "n"), ("<", "n", 32)))
                or any(guard(child) for child in node.get("inner", [])))

    require(guard(assertion) and expr(init) == ("let", "result", 0), "readNBits entry")
    stmt, test, block = tree(loop)
    require((stmt, test) == ("while", ("<=", 8, ("+", OFFSET, "n"))), "readNBits loop")
    tag, eof, decrement, update, advance, shorten, reset = block
    require((tag, eof, decrement) == ("block", EOF, ("-=", "n", ("-", 8, OFFSET))), "consume byte")
    require((advance, shorten, reset) == (("++", ("arr", "stream")), ("--", ("len", "stream")),
                                          ("=", OFFSET, 0)), "advance cursor")
    op, dst, (shift, (cast, ty, mask), amount) = update
    require((op, dst, shift, cast, ty, amount) == ("|=", "result", "<<", "cast", "uint32_t", "n"),
            "position byte")
    stmt, cond, (tag, eof, advance, (op, dst, last)) = tree(final)
    require((stmt, cond, tag, eof, advance, op, dst) ==
            ("branch", "n", "block", EOF, ("+=", OFFSET, ("cast", "unsigned char", "n")), "|=", "result"),
            "consume final bits")
    require(tree(ret) == ("return", ("cast", "int32_t", "result")), "return readNBits")
    # Reassociate |= across recursive calls. The final expression also works for
    # n = 0 on a nonempty stream because the last mask is zero in that case.
    return f"""abbrev Stream := List (BitVec 8) × Fin 8
abbrev Parser := Stream → Option (Nat × Stream)

/-- Consume the current byte when possible, then OR its shifted bits with the remaining read. -/
def readNBits (n : Nat) : Parser
  | ([], o) => if n = 0 then some (0, [], o) else none
  | (b :: bs, o) => do
    if h : 8 ≤ o.val + n then
      let remaining := n - (8 - o.val)
      let (low, rest) ← readNBits remaining (bs, 0)
      return (({bit_expr(mask, "o.val")} <<< remaining) ||| low, rest)
    else
      let next : Fin 8 := ⟨o.val + n, by omega⟩
      return ({bit_expr(last, "next.val")}, b :: bs, next)"""


def closing(unit):
    many, one, clear, ret = body(unit, "simplicity_closeBitstream", ["stream"],
                                  signature="simplicity_err (bitstream *)")
    length = ("len", "stream")
    trailing = ("return", "SIMPLICITY_ERR_BITSTREAM_TRAILING_BYTES")
    padding = ("return", "SIMPLICITY_ERR_BITSTREAM_ILLEGAL_PADDING")
    require(expr(many) == ("branch", ("<", 1, length), trailing), "trailing bytes")
    stmt, test, (block, aligned, check) = expr(one)
    require((stmt, test, block, aligned) == ("branch", ("==", 1, length), "block",
            ("branch", ("==", 0, OFFSET), trailing)), "last byte")
    stmt, (op, zero, bits), failure = check
    require((stmt, op, zero, failure) == ("branch", "!=", 0, ("block", padding)), "padding")
    # Clearing the stream has no observable result after closing.
    lhs, literal = clear["inner"]
    if literal.get("castKind") == "LValueToRValue":
        literal, = literal["inner"]
    require(clear["opcode"] == "=" and expr(lhs) == ("*", "stream")
            and literal["kind"] == "CompoundLiteralExpr" and literal["type"]["qualType"] == "bitstream"
            and list(map(tree, literal["inner"][0]["inner"])) == [0, 0, 0]
            and expr(ret) == ("return", "SIMPLICITY_NO_ERROR"), "close success")
    return f"""inductive Close where
  | done | trailing | padding

def closeBitstream : Stream → Close
  | ([], _) => .done
  | ([b], o) =>
    if o.val = 0 then .trailing
    else if 0 ≠ {bit_expr(bits, "o.val")} then .padding else .done
  | (_ :: _ :: _, _) => .trailing"""


def propagate(x):
    return "branch", ("<", x, 0), ("return", x)


def natural(unit):
    def statements(name, out=False):
        args = ["result", "stream"] if out else ["stream"]
        sig = "int32_t (int32_t *, bitstream *)" if out else "int32_t (bitstream *)"
        return list(map(tree, body(unit, name, args, signature=sig, local_type="int32_t")))

    require(statements("read1Bit") == [("return", ("call", "simplicity_readNBits", 1, "stream"))], "read1Bit")
    read_bit = ("=", OUT, BIT)
    require(statements("decodeUpto1Bit", True) == [
        read_bit, ("branch", ("<=", OUT, 0), ("return", OUT)),
        read_bit, propagate(OUT), ("branch", ("!=", 0, OUT), RANGE),
        read_bit, propagate(OUT), ("return", 1)], "one-bit suffix")

    # On a leading zero the suffix has length zero and value zero. Otherwise
    # decodeUpto1Bit requires a zero length marker, while larger helpers call a decoder.
    widths = {"decodeUpto1Bit": "oneBitWidth"}
    start = [("let", "bit", BIT), propagate("bit")]
    defs = []
    for name in ("decodeUpto3", "decodeUpto15", "decodeUpto65535"):
        code = statements(name)
        _, _, (_, callee, _, _) = code[1]
        require(code == [
            ("let", "result"), ("let", "len", ("call", callee, ("&", "result"), "stream")),
            propagate("len"), ("|=", "result", ("<<", 1, "len")), ("return", "result")], name)
        defs.append(f"def {name} := positive {widths[callee]}")
        if name != "decodeUpto65535":
            helper = name + "Bits"
            branch = statements(helper, True)
            require(branch == start + [("=", OUT, 0),
                ("branch", ("==", 0, "bit"), ("block", ("return", 0)),
                 ("block", ("let", "n", ("call", name, "stream")),
                  ("branch", ("<=", 0, "n"), ("block", ("=", OUT, READ), propagate(OUT))),
                  ("return", "n")))], helper)
            widths[helper] = name

    top = statements("simplicity_decodeUptoMaxInt")
    _, _, _, (_, width, _, guard, _) = top[-1]
    _, _, (_, lower, _) = width
    _, (_, limit, _), _ = guard
    require(lower == "decodeUpto65535" and isinstance(limit, int) and 0 <= limit < 31, "top width")
    require(top == start + [
        ("branch", ("==", 0, "bit"), ("block", ("return", 1)),
         ("block", ("let", "n", ("call", lower, "stream")), propagate("n"),
          ("branch", ("<", limit, "n"), RANGE),
          ("block", ("let", "result", READ), propagate("result"),
           ("return", ("|", ("<<", 1, "n"), "result")))))], "positive integer")

    # Commute the helper ORs to match the top-level OR. A zero-length suffix yields 1.
    levels = "\n".join(defs)
    return f"""def oneBitWidth (s : Stream) : Option (Nat × Stream) := do
  let (marker, t) ← readNBits 1 s
  if marker ≠ 0 then none else some (1, t)

/-- Fold the local suffix output and its caller into one positive-integer step. -/
def positive (width : Parser) (s : Stream) : Option (Nat × Stream) := do
  let (bit, t) ← readNBits 1 s
  if bit = 0 then return (1, t)
  let (n, u) ← width t
  let (result, v) ← readNBits n u
  return ((1 <<< n) ||| result, v)

{levels}

def maxWidth (s : Stream) : Option (Nat × Stream) := do
  let (n, t) ← {lower} s
  if {limit} < n then none else some (n, t)

def decodeUptoMaxInt := positive maxWidth"""


def extract(directory):
    ast = read(directory, "bitstream.c")
    header = "-- Generated by extract_wire.py from bitstream.c. Do not edit by hand."
    return "\n\n".join([header + "\nnamespace ReferenceC.Wire", reader(ast), closing(ast),
                        natural(ast), "end ReferenceC.Wire"])


if __name__ == "__main__":
    print(extract(Path(sys.argv[1])))
