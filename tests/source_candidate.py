"""Extract the path from public encoding to the pre-verification candidate.

Pin the untouched reference, match exact control and data operands, then
translate the expressions that determine recovery. Treat incoming response
coefficients and the later hint rejection bits as arbitrary model inputs.
"""
import argparse
from hashlib import sha256

from defensive_invariants import PINS
from source_recovery import shape, walk
from source_scalars import ROOT, Translator, ast, children, ctype, kind, require

TARGET = ROOT / "proofs" / "CandidateSource.lean"

ENCODE = (
    "{a;len=lp_bytes(tag);k=radix(tag);span=width(tag);memcpy(a,msg,len);"
    "for(i=0,_,(i<Z),++i,{digit=0;for(j=len,_,(j-->0),_,{word=((256*digit)+a[j]);"
    "(a[j]=(uint8_t)(word/k));(digit=(word%k))});u=((int32_t)digit-(int32_t)(k/2));"
    "(lo[i]=((u*span)+(u>=0)))});bad=0;for(j=0,_,(j<len),++j,(bad|=a[j]));"
    "OPENSSL_cleanse(a,sizeof(a));return((bad==0))}"
)
PUT = (
    "{offset=(i*bits),skip=(offset&7);x=((value&((1<<bits)-1))<<skip);(out+=(offset/8));"
    "(out[0]|=(uint8_t)x);if(((skip+bits)>8),(out[1]|=(uint8_t)(x>>8)));"
    "if(((skip+bits)>16),(out[2]|=(uint8_t)(x>>16)))}"
)
FINISH = (
    "{bad=0,weight=0;(visits[0]=(visits[1]=(visits[2]=0)));for(i=0,_,(i<SUFFIX),++i,(out[i]=0));"
    "for(i=0,_,(i<Z),++i,{++visits[0];(bad|=((uint32_t)(z[i]-lo[i])>=(uint32_t)width));"
    "(bad|=((uint32_t)(z[i]+MAX_Z)>(2*MAX_Z)));put_field(out,i,Z_BITS,(uint32_t)(GAMMA1-z[i]))});"
    "for(i=0,_,(i<W),++i,{++visits[1];a=reduce(r[i]);hi=high(a);low=((int32_t)a-(int32_t)(hi*ALPHA));"
    "(low-=((low>(Q/2))*Q));(bad|=((uint32_t)(((low+GAMMA)-BETA)-1)>=((2*(GAMMA-BETA))-1)));"
    "(bad|=((uint32_t)((v[i]+GAMMA)-1)>=((2*GAMMA)-1)));hint=(high(reduce(((int32_t)a+v[i])))!=hi);"
    "for(j=0,_,(j<OMEGA),++j,{++visits[2];take=(hint&(uint32_t)(weight==j));"
    "(out[(Z_BYTES+j)]|=(uint8_t)(i&(0-take)))});(weight+=hint);(bad|=(weight>OMEGA));"
    "(out[((Z_BYTES+OMEGA)+(i/N))]=(uint8_t)weight)});ok=(bad==0);"
    "for(i=0,_,(i<SUFFIX),++i,(out[i]&=(uint8_t)(0-ok)));return(ok)}"
)
LOOP = (
    "while((limit&&key->left),{--limit;--key->left;if((RAND_priv_bytes(w->trial.random,MASK_BYTES)!=1),"
    "{(status=LP_ERROR);break});result=attempt(key,width(tag),w);if((result==LP_OK),"
    "{verified=lp_recover(key->pk,LP_PUBLIC,tag,w->trial.sig,LP_SIGNATURE,w->prefix,len);"
    "if(((verified==LP_OK)&&(CRYPTO_memcmp(w->prefix,msg,len)==0)),{"
    "memcpy(sig,w->trial.sig,LP_SIGNATURE);(status=LP_OK)},(status=LP_ERROR));break});"
    "if((result==LP_ERROR),{(status=LP_ERROR);break});OPENSSL_cleanse(&w->trial,sizeof(w->trial));"
    "OPENSSL_cleanse((w->hash+64),HIGH_BYTES)})"
)


def body(unit, name, args):
    f, = [x for x in unit if x.get("name") == name and kind(x) == "FunctionDecl"
          and children(x) and kind(children(x)[-1]) == "CompoundStmt"]
    require([p["name"] for p in children(f)[:-1]] == args.split(), "parameter order " + name)
    return children(f)[-1]


class Candidate(Translator):
    def cast(self, t, node, how):
        if t == "u8" and ctype(node) == "u32" and how == "IntegralCast":
            return "(" + self.expr(node) + " % 256)"
        if t == "i32" and ctype(node) == "u8" and how == "IntegralCast":
            return "(Int.ofNat " + self.expr(node) + ")"
        return super().cast(t, node, how)

    def expr(self, node):
        if kind(node) == "ArraySubscriptExpr":
            name = shape(node)
            require((name, ctype(node)) in {("a[j]", "u8"), ("z[i]", "i32"),
                                            ("lo[i]", "i32")}, "candidate array read")
            return {"a[j]": "byte", "z[i]": "z", "lo[i]": "lo"}[name]
        if kind(node) == "DeclRefExpr" and node["referencedDecl"]["kind"] != "EnumConstantDecl":
            name = node["referencedDecl"]["name"]
            types = {"k": "u32", "digit": "u32", "word": "u32", "span": "i32",
                     "u": "i32", "width": "i32", "ok": "u32"}
            require(ctype(node) == types[name], "candidate operand type")
            return name
        return super().expr(node)


def extract(unit, mode):
    enc = body(unit, "encode", "tag msg lo")
    put = body(unit, "put_field", "out i bits value")
    finish = body(unit, "finish_trial", "z lo width r v out visits")
    attempt = body(unit, "attempt", "key span w")
    sign = body(unit, "lp44_sign" if mode == 44 else "lp_sign", "key tag msg len limit sig sig_len")
    require(shape(enc) == ENCODE and shape(put) == PUT and shape(finish) == FINISH,
            "encoding, packing or finish control changed")
    require([shape(t) for t in children(attempt)[-2:]] == [
        "ok=finish_trial(w->trial.z,w->lo,span,w->trial.r,w->trial.v,(w->trial.sig+SEED),w->trial.visits)",
        "return(select(full,(int)ok,LP_ERROR))"], "wrong attempt return")
    require(shape(children(children(sign)[9])[0]) ==
            "(!encode(tag,msg,w->lo)||!xof(EVP_shake256(),w->prefix,((66+HEAD)+len),w->hash,64))",
            "encoder before signing")
    require(shape(children(sign)[11]).replace("lp44_recover", "lp_recover") == LOOP,
            "signing loop changed")
    tr = Candidate(unit)
    values = tr.enums
    constants = ["Z", "Z_BITS", "Z_BYTES", "SEED", "OMEGA", "K", "W", "SUFFIX", "MAX_Z", "GAMMA1"]
    for decl in unit:
        if kind(decl) == "EnumDecl":
            for item in children(decl):
                if item.get("name") in constants:
                    val, = children(item)
                    require(kind(val) == "ConstantExpr" and ctype(item) == "i32", "enum type")
                    values[item["name"]] = str(int(val["value"]))
    require([int(values[x]) for x in constants] == (
        [1024, 18, 2304, 32, 80, 4, 1024, 2388, 130993, 131072] if mode == 44 else
        [1280, 20, 3200, 48, 55, 6, 1536, 3261, 524091, 524288]), "changed dimensions")
    def local(name):
        item, = [n for n in walk(enc) if kind(n) == "VarDecl" and n["name"] == name]
        return tr.expr(children(item)[0])
    def rhs(node):
        return children(node)[1]
    def condition(node):
        cast = rhs(node)
        require(cast["castKind"] == "IntegralCast" and ctype(cast) == "u32", "bad accumulation")
        return tr.cond(children(cast)[0])
    _, divide, _, store = children(children(children(enc)[5])[-1])
    _, quotient, rem = children(children(divide)[-1])
    _, edge, limit, write = children(children(children(finish)[3])[-1])
    clear = children(children(finish)[6])[-1]
    guard = children(children(sign)[11])[-1]
    require(kind(guard) == "CompoundStmt", "loop body")
    common = f"""def divide (k digit byte : Nat) : Nat × Nat :=
  let word := {local('word')}
  ({tr.expr(rhs(quotient))}, {tr.expr(rhs(rem))})

def lower (k digit : Nat) (span : Int) : Int :=
  let u := {local('u')}
  {tr.expr(rhs(store))}

def mask (ok : Nat) := {tr.expr(children(rhs(clear))[0])}"""
    specialized = f"""def check{mode} (z lo width : Int) : Bool × Bool :=
  ({condition(edge)}, {condition(limit)})

def field{mode} (z : Int) : Nat := {tr.expr(children(write)[-1])}"""
    return common, specialized


def generate(clang):
    for name, pin in PINS.items():
        require(sha256((ROOT/"reference"/name).read_bytes()).hexdigest() == pin, "source pin " + name)
    a, small = extract(ast(clang, 44), 44)
    b, large = extract(ast(clang, 65), 65)
    require(a == b, "mode-dependent encoder or final mask")
    return f"""import ScalarModel

/- Generated by tests/source_candidate.py. Operands are in source order. -/
namespace LatticePost.Reference.CSource.Candidate.Source
open CValue

{a}

{small}

{large}

end LatticePost.Reference.CSource.Candidate.Source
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
        require(text == TARGET.read_text(), "stale pre-verification candidate expressions")
    print("Matched encoding, finishing, candidate call and retry control in both modes.")
