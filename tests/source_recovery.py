"""Match both C recovery bodies, extract arithmetic, layout and verifier parameters.

The accepted syntax is deliberately small. Control and memory semantics for
the matched forms are given separately in Lean. Reject changes at the boundary.
"""
import argparse
import json

from source_scalars import ROOT, Translator, ast, children, ctype, kind, require

TARGET = ROOT / "proofs" / "RecoverySource.lean"


def shape(n):
    """Compact syntax retaining the order and nesting of all terms and effects."""
    if not n:
        return "_"
    k = kind(n)
    args = list(map(shape, children(n)))
    joined = ",".join(args)
    if k in {"ParenExpr", "ImplicitCastExpr"}:
        if k == "ImplicitCastExpr":
            require(n["castKind"] in {"LValueToRValue", "FunctionToPointerDecay",
                    "IntegralCast", "ArrayToPointerDecay", "BitCast", "NoOp",
                    "NullToPointer"}, "unrecognized conversion")
        x, = args
        return x
    if k == "MemberExpr":
        base, = args
        return base + ("->" if n["isArrow"] else ".") + n["name"]
    if k == "BreakStmt":
        require(not args, "unexpected break")
        return "break"
    if k == "WhileStmt":
        return "while(" + joined + ")"
    if k == "DeclRefExpr":
        return n["referencedDecl"]["name"].replace("lp44_bytes", "lp_bytes")
    if k in {"IntegerLiteral", "StringLiteral"}:
        return n["value"]
    if k == "CStyleCastExpr":
        return "(" + n["type"]["qualType"] + ")" + joined
    if k == "VarDecl":
        return n["name"] + ("=" + joined if args else "")
    if k == "DeclStmt":
        return joined
    if k == "CompoundStmt":
        return "{" + ";".join(args) + "}"
    if k == "CallExpr":
        return args[0] + "(" + ",".join(args[1:]) + ")"
    if k in {"BinaryOperator", "CompoundAssignOperator"}:
        a, b = args
        return "(" + a + n["opcode"] + b + ")"
    if k == "UnaryOperator":
        return joined + n["opcode"] if n["isPostfix"] else n["opcode"] + joined
    if k == "UnaryExprOrTypeTraitExpr":
        require(n["name"] == "sizeof" and len(args) == 1, "unexpected trait")
        return "sizeof(" + joined + ")"
    if k == "ArraySubscriptExpr":
        a, b = args
        return a + "[" + b + "]"
    require(k in {"ConditionalOperator", "ForStmt", "IfStmt", "ReturnStmt"}, k)
    return {"ConditionalOperator": "select", "ForStmt": "for", "IfStmt": "if",
            "ReturnStmt": "return"}[k] + "(" + joined + ")"


def function(unit, name, names, storage=None):
    f, = [x for x in unit if x.get("name") == name and kind(x) == "FunctionDecl"
          and children(x) and kind(children(x)[-1]) == "CompoundStmt"]
    params = children(f)[:-1]
    require(all(kind(p) == "ParmVarDecl" for p in params)
            and [p["name"] for p in params] == names, "parameter order " + name)
    prototype = "int (" + ", ".join(p["type"]["qualType"] for p in params) + ")"
    require(f["type"]["qualType"] == prototype and f.get("storageClass") == storage
            and not f.get("variadic"), "signature " + name)
    return f


DECODE = (
    "{k=radix(tag),span=(unsigned int)width(tag);len=lp_bytes(tag);memset(msg,0,len);"
    "for(i=Z,_,(i-->0),_,{z=(GAMMA1-(int32_t)field(response,i,Z_BITS));"
    "mag=(unsigned int)select((z<0),-z,z);if((!mag||(mag>((k/2)*span))),return(0));"
    "d=((mag-1)/span);carry=select((z>0),((k/2)+d),(((k/2)-1)-d));"
    "for(j=0,_,(j<len),++j,{(carry+=(k*msg[j]));(msg[j]=(uint8_t)carry);(carry>>=8)});"
    "if(carry,return(0))});return(1)}"
)

RECOVER = (
    "{input;if(!msg,return(LP_INVALID));memset(msg,0,len);"
    "if((((((!pk||!sig)||(pk_len!=LP_PUBLIC))||(sig_len!=LP_SIGNATURE))||!len)||"
    "(len!=lp_bytes(tag))),return(LP_INVALID));memcpy(input,label,sizeof(label));"
    "(input[sizeof(label)]=tag);status=LP_INVALID;"
    "if(decode(tag,(sig+SEED),(input+HEAD)),{"
    'pub=EVP_PKEY_new_raw_public_key_ex((void *)0,"ML-DSA-MODE",(void *)0,pk,pk_len);'
    "ctx=EVP_MD_CTX_new();(status=LP_ERROR);"
    "if(((pub&&ctx)&&(EVP_DigestVerifyInit(ctx,(void *)0,(void *)0,(void *)0,pub)==1)),"
    "{ok=EVP_DigestVerify(ctx,sig,sig_len,input,(HEAD+len));"
    "if((ok==1),{memcpy(msg,(input+HEAD),len);(status=LP_OK)},if((ok==0),(status=LP_INVALID)))});"
    "EVP_MD_CTX_free(ctx);EVP_PKEY_free(pub)});OPENSSL_cleanse(input,sizeof(input));return(status)}"
)


def walk(n):
    if n:
        yield n
        for c in children(n):
            yield from walk(c)


def bindings(f, types):
    local = {}
    for node in walk(f):
        if kind(node) in {"ParmVarDecl", "VarDecl"}:
            name = node["name"]
            require(name not in local and node["type"]["qualType"] == types[name]
                    and "storageClass" not in node and "tls" not in node, "binding " + name)
            local[name] = node
        if kind(node) == "DeclRefExpr":
            decl = node["referencedDecl"]
            if decl["kind"] in {"ParmVarDecl", "VarDecl"} and decl["name"] != "label":
                require(local[decl["name"]]["id"] == decl["id"], "shadowed variable")
    require(set(local) == set(types), "missing variable")
    return local


class Decoder(Translator):
    def expr(self, n):
        if kind(n) == "UnaryOperator" and n["opcode"] == "-":
            arg, = children(n)
            require(ctype(n) == ctype(arg) == "i32", "signed negation")
            return "(-" + self.expr(arg) + ")"
        if kind(n) == "ArraySubscriptExpr":
            require(shape(n) == "msg[j]" and ctype(n) == "u8", "byte access")
            return "byte"
        return super().expr(n)

    def terms(self, dec):
        env = bindings(dec, {"tag": "uint8_t", "response": "const uint8_t *", "msg": "uint8_t *",
            "k": "unsigned int", "span": "unsigned int", "len": "size_t", "i": "unsigned int",
            "z": "int32_t", "mag": "unsigned int", "d": "unsigned int", "carry": "unsigned int",
            "j": "size_t"})
        self.locals = {x["id"]: (name, ctype(x)) for name, x in env.items()
                       if name not in ("response", "msg")}
        body = children(children(children(dec)[-1])[3])[-1]
        reject = children(children(body)[2])[0]
        loop = children(body)[5]
        add, store, shift = children(children(loop)[-1])
        require(ctype(add) == ctype(shift) == "u32" and ctype(store) == "u8", "byte update")
        def init(name):
            value, = children(env[name])
            return self.expr(value)
        return f"""def magnitude (z : Int) : Nat :=
  {init('mag')}

def reject (mag k span : Nat) : Bool :=
  {self.cond(reject)}

def firstCarry (z : Int) (mag k span : Nat) : Nat :=
  let d := {init('d')}
  {init('carry')}

def update (carry k byte : Nat) : Nat × Nat :=
  let carry := add32 carry {self.expr(children(add)[1])}
  (carry % 256, carry >>> {self.expr(children(shift)[1])})"""


# Emit a control tree straight from Clang, in continuation form. Leaves
# with side effects become single instructions. The Lean interpreter owns
# their semantics. Branches, early returns and short-circuit edges come
# from the syntax, including the fallthrough after verification.
OPS = {
    "input": "allocateFrame",
    "memset(msg,0,len)": "clear",
    "memcpy(input,label,sizeof(label))": "label",
    "(input[sizeof(label)]=tag)": "tag",
    "status=LP_INVALID": "invalid",
    'pub=EVP_PKEY_new_raw_public_key_ex((void *)0,"ML-DSA-MODE",(void *)0,pk,pk_len)': "load",
    "ctx=EVP_MD_CTX_new()": "allocate",
    "(status=LP_ERROR)": "error",
    "ok=EVP_DigestVerify(ctx,sig,sig_len,input,(HEAD+len))": "verify",
    "memcpy(msg,(input+HEAD),len)": "copy",
    "(status=LP_OK)": "ok",
    "(status=LP_INVALID)": "invalid",
    "EVP_MD_CTX_free(ctx)": "freeContext",
    "EVP_PKEY_free(pub)": "freeKey",
    "OPENSSL_cleanse(input,sizeof(input))": "cleanse",
}

TESTS = {
    "!msg": "nullOutput", "!pk": "nullKey", "!sig": "nullSignature",
    "(pk_len!=LP_PUBLIC)": "keySize", "(sig_len!=LP_SIGNATURE)": "signatureSize",
    "!len": "empty", "(len!=lp_bytes(tag))": "length",
    "decode(tag,(sig+SEED),(input+HEAD))": "decode",
    "pub": "haveKey", "ctx": "haveContext",
    "(EVP_DigestVerifyInit(ctx,(void *)0,(void *)0,(void *)0,pub)==1)": "init",
    "(ok==1)": "accepted", "(ok==0)": "rejected",
}


def program(body, mode):
    lines = []

    def block(text):
        name = "b" + str(len(lines))
        lines.append(f"  let {name} : Code := {text}")
        return name

    def branch(test, yes, no):
        if kind(test) == "BinaryOperator" and test["opcode"] in ("&&", "||"):
            l, r = children(test)
            tail = branch(r, yes, no)
            if test["opcode"] == "&&":
                return branch(l, tail, no)
            return branch(l, yes, tail)
        return block(f".branch .{TESTS[shape(test)]} {yes} {no}")

    def emit(node, tail):
        k = kind(node)
        if k == "ReturnStmt":
            return {"return(status)": ".done", "return(LP_INVALID)": ".invalid"}[shape(node)]
        if k == "CompoundStmt":
            for child in reversed(children(node)):
                tail = emit(child, tail)
            return tail
        require(tail is not None, "missing continuation")
        if k == "IfStmt":
            test, then, *other = children(node)
            yes = emit(then, tail)
            no = emit(other[0], tail) if other else tail
            return branch(test, yes, no)
        op = OPS[shape(node).replace(f'"ML-DSA-{mode}"', '"ML-DSA-MODE"')]
        return block(f".next .{op} {tail}")

    start = emit(body, None)
    return "\n".join(lines + ["  " + start])


def control(code):
    return f"""import RecoveryCall

/- Generated by tests/source_recovery.py. Both builds produce this control tree. -/
namespace LatticePost.Reference.CSource.Recovery.Control
inductive Action
  | allocateFrame | clear | label | tag | invalid | load | allocate | error
  | verify | copy | ok | freeContext | freeKey | cleanse

inductive Test
  | nullOutput | nullKey | nullSignature | keySize | signatureSize | empty | length
  | decode | haveKey | haveContext | init | accepted | rejected

inductive Code
  | done | invalid
  | next (op : Action) (rest : Code)
  | branch (test : Test) (yes no : Code)

def program : Code :=
{code}

end LatticePost.Reference.CSource.Recovery.Control
"""


def extract(unit, mode):
    dec = function(unit, "decode", ["tag", "response", "msg"], "static")
    rec = function(unit, "lp44_recover" if mode == 44 else "lp_recover",
                   ["pk", "pk_len", "tag", "sig", "sig_len", "msg", "len"])
    require(shape(children(dec)[-1]) == DECODE, "decode control or operands changed")
    require(shape(children(rec)[-1]) == RECOVER.replace("MODE", str(mode)), "recovery path changed")
    values = {}
    for decl in unit:
        if kind(decl) == "EnumDecl":
            for item in children(decl):
                name = item.get("name")
                if name in {"LP_PUBLIC", "LP_SIGNATURE", "LP_OK", "LP_INVALID", "LP_ERROR",
                            "LP_MAX_MESSAGE", "SEED", "Z", "Z_BITS", "GAMMA1", "HEAD"}:
                    v, = [c for c in walk(item) if kind(c) == "ConstantExpr"]
                    values[name] = int(v["value"])
    require([values[n] for n in ("LP_OK", "LP_INVALID", "LP_ERROR")] == [1, 0, -2], "status codes")
    label, = [x for x in unit if kind(x) == "VarDecl" and x.get("name") == "label"]
    string, = children(label)
    require(kind(string) == "StringLiteral", "label is not a string")
    raw = json.loads(string["value"]).encode("ascii") + b"\x00"
    require(len(raw) + 1 == values["HEAD"] and label["type"]["qualType"] ==
            f"const uint8_t[{len(raw)}]", "label length")
    bindings(rec, {"pk": "const uint8_t *", "pk_len": "size_t", "tag": "uint8_t",
        "sig": "const uint8_t *", "sig_len": "size_t", "msg": "uint8_t *", "len": "size_t",
        "input": f"uint8_t[{values['HEAD'] + values['LP_MAX_MESSAGE']}]", "status": "int",
        "pub": "EVP_PKEY *", "ctx": "EVP_MD_CTX *", "ok": "int"})
    fields = ", ".join(str(values[n]) for n in
                       ("LP_PUBLIC", "LP_SIGNATURE", "SEED", "Z", "Z_BITS", "GAMMA1", "HEAD"))
    return program(children(rec)[-1], mode), Decoder(unit).terms(dec), (
        f"def layout{mode} : Layout :=\n  ⟨{fields},\n    {list(raw)}⟩")


def generate(clang):
    x, a, left = extract(ast(clang, 44), 44)
    y, b, right = extract(ast(clang, 65), 65)
    require(x == y, "different recovery control")
    require(a == b, "different arithmetic")
    return control(x), f"""import LoopSource

/- Generated by tests/source_recovery.py. See RecoveryScan for the loop semantics. -/
namespace LatticePost.Reference.CSource.Recovery
open CValue

structure Layout where
  publicBytes : Nat
  signatureBytes : Nat
  seed : Nat
  count : Nat
  bits : Nat
  gamma : Nat
  head : Nat
  label : List (Fin 256)

{left}

{right}

{a}

end LatticePost.Reference.CSource.Recovery
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    tree, output = generate(args.clang)
    for file, data in [(TARGET, output), (TARGET.with_name("RecoveryProgram.lean"), tree)]:
        if args.write:
            file.write_text(data)
        else:
            require(file.read_text() == data, f"stale definitions in {file.name}")
    print("Checked both decoder and recovery bodies, layouts, labels and arithmetic.")
