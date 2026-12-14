"""Read the Clang expressions, declarations and switches used by the pinned C functions."""

import json
import subprocess


def require(condition, detail):
    if not condition:
        raise ValueError(f"Unsupported reference C form: {detail}")


def declarations(directory, file):
    command = ["clang", "-std=c11", "-Iinclude", "-DNO_SHA_NI_FLAG", "-D_FORTIFY_SOURCE=0",
               "-fsyntax-only", "-Xclang", "-ast-dump=json", file]
    unit = json.loads(subprocess.check_output(command, cwd=directory))
    return unit["inner"]


def read(directory, file):
    return {n["name"]: n for n in declarations(directory, file) if n.get("name") and n.get("inner")}


def check_type(decl, expected):
    actual = decl["type"]["qualType"].replace("_Bool", "bool")
    require(actual == expected, f"{decl['name']} has type {actual}, expected {expected}")


def body(unit, name, params, *, signature=None, local_type=None):
    function = unit[name]
    if signature is not None:
        check_type(function, signature)

    *args, block = function["inner"]
    require([a.get("name") for a in args] == params and block["kind"] == "CompoundStmt", name)
    statements = block["inner"]
    if local_type is not None:
        locals_ = (s for s in statements if s["kind"] == "DeclStmt")
        for decl in locals_:
            for var in decl["inner"]:
                check_type(var, local_type)
    return statements


def expr(node):
    args = node.get("inner", [])
    match node["kind"]:
        case "ImplicitCastExpr" | "ParenExpr" | "ConstantExpr":
            return expr(args[0])
        case "DeclRefExpr":
            return node["referencedDecl"]["name"]
        case "IntegerLiteral":
            return int(node["value"])
        case "BinaryOperator" | "UnaryOperator":
            return (node["opcode"], *map(expr, args))
        case "MemberExpr":
            return (node["name"], expr(args[0])) if node["name"] else expr(args[0])
        case "ArraySubscriptExpr":
            return ("at", *map(expr, args))
        case "CompoundLiteralExpr":
            return ("literal", node["type"]["qualType"], *expr(args[0]))
        case "CStyleCastExpr":
            return ("cast", node["type"]["qualType"], expr(args[0]))
        case "IfStmt":
            return ("branch", *map(expr, args))
        case "CompoundStmt":
            return ("block", *map(expr, args))
        case "ConditionalOperator":
            return ("if", *map(expr, args))
        case "CallExpr":
            return ("call", *map(expr, args))
        case "UnaryExprOrTypeTraitExpr":
            return (node["name"], node["argType"]["qualType"])
        case "ReturnStmt":
            return ("return", expr(args[0]))
        case "InitListExpr":
            return list(map(expr, args))
        case "DeclStmt":
            var, = args
            return ("let", var["name"], expr(var["inner"][0]))
        case other:
            raise ValueError(f"Unexpected AST node {other}")


def switch(node, subject, translate=expr):
    """Execute labels in source order, retaining fallthrough until return or break."""
    test, block = node["inner"]
    require(node["kind"] == "SwitchStmt" and expr(test) == subject, subject)
    branches = {}
    active = []
    for stmt in block["inner"]:
        while stmt["kind"] == "CaseStmt":
            label, stmt = stmt["inner"]
            tag = expr(label)
            require(tag not in branches, tag)
            branches[tag] = []
            active.append(tag)

        match stmt["kind"]:
            case "BreakStmt":
                active.clear()
            case "AttributedStmt":
                require([s["kind"] for s in stmt["inner"]] == ["FallThroughAttr", "NullStmt"], "attribute")
            case _:
                for tag in active:
                    branches[tag].append(translate(stmt))
                if stmt["kind"] == "ReturnStmt":
                    active.clear()
    return branches
