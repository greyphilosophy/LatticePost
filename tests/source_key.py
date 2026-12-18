"""Match both expanded-key paths and extract their integer operations."""
import argparse
from hashlib import sha256

from defensive_invariants import PINS
from source_candidate import body
from source_poly import Poly
from source_recovery import shape, walk
from source_scalars import ROOT, ast, callee, children, ctype, kind, require

TARGET = ROOT / "proofs" / "KeySource.lean"
MATRIX = (
    "{in,bytes;memcpy(in,key->pk,32);for(i=0,_,(i<K),++i,{for(j=0,_,(j<L),++j,"
    "{(in[32]=(uint8_t)j);(in[33]=(uint8_t)i);if(!xof(EVP_shake128(),in,sizeof(in),bytes,"
    "sizeof(bytes)),return(0));n=0;for(k=0,_,((n<N)&&((k+2)<sizeof(bytes))),(k+=3),"
    "{a=((bytes[k]|((uint32_t)bytes[(k+1)]<<8))|(((uint32_t)bytes[(k+2)]&127)<<16));"
    "if((a<Q),(key->a[i][j].x[n++]=a))});if((n!=N),return(0))})});return(1)}"
)
KEY = (
    "{roots(&key->root);if((!expand_matrix(key)||!xof(EVP_shake256(),key->pk,LP_PUBLIC,"
    "key->tr,sizeof(key->tr))),return(0));bad=((CRYPTO_memcmp(raw,key->pk,32)!=0)|"
    "(CRYPTO_memcmp((raw+64),key->tr,64)!=0));for(i=0,_,(i<(L+K)),++i,"
    "{p=select((i<L),&key->s1[i],&key->s2[(i-L)]);for(j=0,_,(j<N),++j,"
    "{t=field((raw+128),((i*N)+j),SHORT_BITS);(bad|=(t>(2*ETA)));"
    "(p->x[j]=reduce((ETA-(int32_t)t)))});if((i<L),ntt(p,&key->root))});tmp;"
    "for(i=0,_,(i<K),++i,{dot(&tmp,key->a[i],key->s1,&key->root);for(j=0,_,(j<N),++j,"
    "{x=subtract_q((tmp.x[j]+key->s2[i].x[j]));top=field((key->pk+32),((i*N)+j),10);"
    "low=(4096-(int32_t)field((raw+T0_OFFSET),((i*N)+j),13));"
    "(bad|=(((x+4095)>>13)!=top));(bad|=(((int32_t)x-(int32_t)(8192*top))!=low));"
    "(key->t0[i].x[j]=reduce(low))});ntt(&key->s2[i],&key->root);ntt(&key->t0[i],&key->root)});"
    "OPENSSL_cleanse(&tmp,sizeof(tmp));return((bad==0))}"
)


class Key(Poly):
    def expr(self, node):
        if kind(node) == "ArraySubscriptExpr":
            name = shape(node)
            require(ctype(node) == ("u8" if name.startswith("bytes") else "u32"), name)
            return {"bytes[k]": "u", "bytes[(k+1)]": "v", "bytes[(k+2)]": "w",
                    "tmp.x[j]": "row", "key->s2[i].x[j]": "second"}[name]
        if kind(node) == "CallExpr" and callee(children(node)[0]) == "field":
            require(ctype(node) == "u32", "field result")
            return "bottom"
        return super().expr(node)

    def comparison(self, node):
        left, right = children(node)
        require(ctype(left) == "u32" and node["opcode"] == "|=" and
                ctype(right) == "u32" and right["castKind"] == "IntegralCast", "flag")
        test, = children(right)
        while kind(test) == "ParenExpr":
            test, = children(test)
        x, y = children(test)
        require(ctype(x) == ctype(y) and ctype(test) == "i32", "comparison")
        op = {">": ">", "!=": "≠"}[test["opcode"]]
        return f"decide ({self.expr(x)} {op} {self.expr(y)})"


def extract(unit, mode):
    tr = Key(unit)
    tr.locals = {}
    matrix = body(unit, "expand_matrix", "key")
    key = body(unit, "expand_key", "key raw")
    require(shape(matrix) == MATRIX and shape(key) == KEY, "changed expansion body")
    enums = ("ETA", "K", "L", "SHORT_BITS", "SK", "T0_OFFSET", "LP_PUBLIC")
    for enum in (d for d in unit if kind(d) == "EnumDecl"):
        for item in children(enum):
            if item.get("name") in enums:
                val, = children(item)
                require(kind(val) == "ConstantExpr" and ctype(item) == "i32", "parameter")
                tr.enums[item["name"]] = val["value"]
    sizes = (2, 4, 4, 3, 2560, 896, 1312) if mode == 44 else (4, 6, 5, 4, 4032, 1536, 1952)
    require(tuple(int(tr.enums[n]) for n in enums) == sizes and tr.enums["N"] == "256", "layout")
    for block in (matrix, key):
        for n in walk(block):
            if kind(n) != "VarDecl":
                continue
            name = n["name"]
            types = {"in": "uint8_t[34]", "bytes": "uint8_t[1024]", "tmp": "poly", "p": "poly *"}
            if name in types:
                require(n["type"]["qualType"] == types[name], name)
            else:
                require(ctype(n) == ("i32" if name == "low" else "u32"), name)
                tr.locals[n["id"]] = (name, ctype(n))

    def init(decl):
        return children(children(decl)[0])[0]

    def loop(node):
        return children(children(node)[-1])

    a, test = loop(loop(loop(children(matrix)[2])[0])[4])
    t, flag, store = loop(loop(children(key)[3])[1])
    x, top, low, flag1, flag2, save = loop(loop(children(key)[5])[1])
    fields = [init(t), init(top), children(children(init(low))[1])[0]]
    for f in fields:
        require(callee(children(f)[0]) == "field" and ctype(f) == "u32" and
                all(ctype(arg) == "u32" for arg in children(f)[2:]), "field arguments")
    offsets = [tr.expr(children(f)[2]) for f in fields]
    require(len(set(offsets)) == 1, "field indices")
    common = f"""def triple (u v w : Nat) := {tr.expr(init(a))}
def take (a : Nat) := {tr.cond(children(test)[0])}
def index (i j : Nat) := {offsets[0]}
def combine (row second : Nat) := {tr.expr(init(x))}
def lowPart (bottom : Nat) := {tr.expr(init(low))}
def highBad (x top : Nat) := {tr.comparison(flag1)}
def lowBad (x top : Nat) (low : Int) := {tr.comparison(flag2)}
def storeLow (low : Int) := {tr.expr(children(save)[1])}"""
    specific = f"""def shortBad{mode} (t : Nat) := {tr.comparison(flag)}
def shortWord{mode} (t : Nat) := {tr.expr(children(store)[1])}"""
    return common, specific


def generate(clang):
    for name, pin in PINS.items():
        require(sha256((ROOT/"reference"/name).read_bytes()).hexdigest() == pin, "source pin "+name)
    a, small = extract(ast(clang, 44), 44)
    b, large = extract(ast(clang, 65), 65)
    require(a == b, "inconsistent common operations")
    return f"""import LoopSource

/- Generated by tests/source_key.py. Buffer and iteration semantics are separate. -/
namespace LatticePost.Reference.CSource.Expansion
open CValue

{a}

{small}

{large}

end LatticePost.Reference.CSource.Expansion
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    text = generate(args.clang)
    if args.write:
        TARGET.write_text(text)
    else:
        require(text == TARGET.read_text(), "stale key expressions")
    print("Matched both matrix and key expansion bodies and key layouts.")
