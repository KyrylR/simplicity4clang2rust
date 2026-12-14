"""Extract scalar semantics at the C frame read/write boundary."""

from clang_ast import body, expr, require

PARAMS = ["dst", "src", "env"]
SIGNATURE = "bool (frameItem *, frameItem, const txEnv *)"
UNUSED = ("cast", "void", "env")
NAMES = {"eq": "equal", "le": "le", "lt": "lt", "min": "minimum", "max": "maximum",
         "add": "add", "subtract": "subtract", "div_mod": "divMod"}


def scalar(tree, bits):
    match tree:
        case ("==", "x", "y"):
            return "x == y"
        case ("<" | "<=" as op, "x", "y"):
            return f"decide (x.toNat {op} y.toNat)"
        case ("<", ("-", ("*", 1, limit), "y"), "x") if limit == 2**bits - 1:
            return "decide (2 ^ n - 1 - y.toNat < x.toNat)"
        case ("cast", kind, ("+" | "-" as op, ("*", 1, "x"), "y")) if kind == f"uint_fast{bits}_t":
            return f"x {op} y"
        case ("if", ("<", "x", "y"), "x" | "y" as yes, "x" | "y" as no):
            return f"if x.toNat < y.toNat then {yes} else {no}"
        case ("if", ("==", 0, "y"), 0 | "x" as fallback, ("/" | "%" as op, "x", "y")):
            return f"if y.toNat = 0 then {fallback} else BitVec.ofNat n (x.toNat {op} y.toNat)"
        case _:
            raise ValueError(f"Unexpected scalar operation {tree}")


def outputs(unit, name, bits):
    fn = f"simplicity_{name}_{bits}"
    scalar_type = "bool" if bits == 1 else f"uint_fast{bits}_t"
    statements = body(unit, fn, PARAMS, signature=SIGNATURE, local_type=scalar_type)
    ignore, x, y, *writes, ret = map(expr, statements)
    read = ("call", "readBit" if bits == 1 else f"simplicity_read{bits}", ("&", "src"))
    require(ignore == UNUSED and ret == ("return", 1), fn)
    require((x, y) == (("let", "x", read), ("let", "y", read)), fn)

    types, values = [], []
    for call, write, target, value in writes:
        require(call == "call" and target == "dst", fn)
        types.append({"writeBit": "Bool", f"simplicity_write{bits}": "BitVec n"}[write])
        values.append(scalar(value, bits))

    result = values[0] if len(values) == 1 else "(" + ",\n   ".join(values) + ")"
    return " × ".join(types), result


def jets(unit):
    verify = list(map(expr, body(unit, "simplicity_verify", PARAMS, signature=SIGNATURE)))
    require(verify == [UNUSED, ("cast", "void", "dst"), ("return", ("call", "readBit", ("&", "src")))],
            "simplicity_verify")
    yield "def verify (bit : Bool) : Option Unit := if bit then some () else none"

    for name, lean_name in NAMES.items():
        widths = [8, 16, 32, 64]
        if name == "eq":
            widths.append(1)
        # Only share a Lean definition when all macro expansions have the same normalized body.
        (ty, rhs), = {outputs(unit, name, w) for w in widths}
        yield f"def {lean_name} {{n : Nat}} (x y : BitVec n) : {ty} :=\n  {rhs}"
