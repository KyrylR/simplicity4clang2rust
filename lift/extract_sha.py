"""Lift the reference portable compressor after checking its unrolled register allocation."""

from clang_ast import body, expr, require

OPS = {"&": "&&&", "|": "|||", "^": "^^^", "+": "+", ">>": ">>>", "<<": "<<<"}
HELPERS = {"Ch": "xyz", "Maj": "xyz", "Sigma0": "x", "Sigma1": "x", "sigma0": "x", "sigma1": "x"}
ROUND = "void (uint32_t, uint32_t, uint32_t, uint32_t *, uint32_t, uint32_t, uint32_t, uint32_t *, uint32_t)"


def word(tree, names):
    match tree:
        case str(x):
            return names[x]
        case ("*", 1, arg) | ("*", arg):
            # uint32_t is unsigned int on this target. Pointer reads use the incoming register.
            return word(arg, names)
        case ("call", fn, *args) if fn in HELPERS:
            return "(" + " ".join([fn, *(word(a, names) for a in args)]) + ")"
        case (op, x, int(n)) if op in (">>", "<<") and 0 <= n < 32:
            return f"({word(x, names)} {OPS[op]} {n})"
        case (op, x, y) if op in OPS:
            return f"({word(x, names)} {OPS[op]} {word(y, names)})"
        case _:
            raise ValueError(f"Unexpected word expression {tree}")


def helper(unit, name, args):
    params = ", ".join(["uint32_t"] * len(args))
    result, = body(unit, name, list(args), signature=f"uint32_t ({params})")
    kind, value = expr(result)
    require(kind == "return", name)
    rhs = word(value, {x: x for x in args})
    return f"def {name} ({' '.join(args)} : BitVec 32) : BitVec 32 :=\n  {rhs}"


def round_body(unit):
    names = {x: f"s.w{i}" for i, x in enumerate("abcdefgh")}
    names["k"] = "(ki + wi)"
    lines = []
    for stmt in body(unit, "Round", list("abcdefghk"), signature=ROUND, local_type="uint32_t"):
        operation, target, rhs = expr(stmt)
        match operation, target:
            case "let", "t1" | "t2":
                lines.append(f"  let {target} := {word(rhs, names)}")
                names[target] = target
            case "=", ("*", "d" | "h" as register):
                names[register] = word(rhs, names)
            case _:
                raise ValueError(f"Unexpected round statement {target}")
    # Each call rotates the registers. Updated h becomes a and d becomes e.
    fields = ", ".join(names[x] for x in "habcdefg")
    return "\n".join([*lines, f"  ⟨{fields}⟩"])


def schedule_word(index, assignment):
    """Rename each slot of the circular array by its distance from the next word."""
    # The final two words need no write-back. Their first possible reuse is two rounds later.
    if index >= 62:
        rhs = assignment
    else:
        op, slot, rhs = assignment
        require((op, slot) == ("=", f"w{index % 16}"), assignment)
    if index < 16:
        require(rhs == ("at", "chunk", index), rhs)
        return None

    slots = {f"w{(index - d) % 16}": f"(back {d})" for d in range(2, 17)}
    return word(rhs, slots)


def compression(unit):
    require(expr(unit["simplicity_sha256_compression"]["inner"][0]) == "sha256_compression_portable",
            "default SHA dispatch")
    state, slots, *steps = body(unit, "sha256_compression_portable", ["s", "chunk"],
                                signature="void (uint32_t *, const uint32_t *)", local_type="uint32_t")
    initial = [(v["name"], expr(v["inner"][0])) for v in state["inner"]]
    require(initial == [(r, ("at", "s", i)) for i, r in enumerate("abcdefgh")], initial)
    require([v["name"] for v in slots["inner"]] == [f"w{i}" for i in range(16)], "schedule slots")
    require(len(steps) == 64 + 8, "round count")

    constants = []
    schedule = set()
    for i, stmt in enumerate(steps[:64]):
        call, fn, *registers, message = expr(stmt)
        rotation = "abcdefgh"[-(i % 8):] + "abcdefgh"[:-(i % 8)]
        expected = [("&", r) if j in (3, 7) else r for j, r in enumerate(rotation)]
        require((call, fn, registers) == ("call", "Round", expected), f"registers at round {i}")
        op, k, assignment = message
        require(op == "+" and isinstance(k, int), message)
        constants.append(f"0x{k:08x}#32")
        if rhs := schedule_word(i, assignment):
            schedule.add(rhs)

    for i, register in enumerate("abcdefgh"):
        cell = ("at", "s", i)
        require(expr(steps[64 + i]) == ("=", cell, ("+", ("*", 1, cell), register)), "feed forward")

    # All 48 expansions must use the same expression after renaming.
    next_word, = schedule
    keys = ",\n   ".join(", ".join(constants[i:i+4]) for i in range(0, 64, 4))
    helpers = "\n\n".join(helper(unit, name, args) for name, args in HELPERS.items())
    return f"""{helpers}

def round (s : Hash256) (ki wi : BitVec 32) : Hash256 :=
{round_body(unit)}

def keys : List (BitVec 32) :=
  [{keys}]

def extend (ws : List (BitVec 32)) : List (BitVec 32) :=
  let back := fun d => ws.getD (ws.length - d) 0#32
  ws ++ [{next_word}]

def expand : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, ws => ws
  | n + 1, ws => extend (expand n ws)

def compress (s : Hash256) (words : List (BitVec 32)) : Hash256 :=
  let t := (keys.zip (expand 48 words)).foldl (fun acc (ki, wi) => round acc ki wi) s
  ⟨s.w0 + t.w0, s.w1 + t.w1, s.w2 + t.w2, s.w3 + t.w3,
   s.w4 + t.w4, s.w5 + t.w5, s.w6 + t.w6, s.w7 + t.w7⟩

def block (iv l r : Hash256) : Hash256 :=
  compress iv [l.w0, l.w1, l.w2, l.w3, l.w4, l.w5, l.w6, l.w7,
               r.w0, r.w1, r.w2, r.w3, r.w4, r.w5, r.w6, r.w7]"""
