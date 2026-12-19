"""Extract the integer polynomial operations from the two pinned C builds."""
import argparse
from hashlib import sha256

from defensive_invariants import PINS
from source_candidate import body
from source_loops import Loops
from source_recovery import shape, walk
from source_scalars import ROOT, ast, callee, children, ctype, kind, require

TARGET = ROOT / "proofs" / "PolySource.lean"
ROOTS = ("{x=1;for(i=0,_,(i<N),++i,{j=0;for(b=0,_,(b<8),++b,"
         "(j=((2*j)+((i>>b)&1))));(r->x[j]=x);(x=mul(x,1753))})}")
NTT = ("{m=0;for(len=128,_,len,(len>>=1),{for(start=0,_,(start<N),(start+=(2*len)),"
       "{a=r->x[++m];for(j=start,_,(j<(start+len)),++j,{u=p->x[j],v=mul(p->x[(j+len)],a);"
       "(p->x[j]=subtract_q((u+v)));(p->x[(j+len)]=subtract_q(((u+Q)-v)))})})})}")
INVERSE = ("{m=N;for(len=1,_,(len<N),(len<<=1),{for(start=0,_,(start<N),(start+=(2*len)),"
           "{a=(Q-r->x[--m]);for(j=start,_,(j<(start+len)),++j,{u=p->x[j],v=p->x[(j+len)];"
           "(p->x[j]=subtract_q((u+v)));(p->x[(j+len)]=mul(subtract_q(((u+Q)-v)),a))})})});"
           "for(j=0,_,(j<N),++j,(p->x[j]=mul(p->x[j],8347681)))}")
DOT = ("{for(i=0,_,(i<N),++i,{sum=0;for(j=0,_,(j<L),++j,"
       "(sum=subtract_q((sum+mul(row[j].x[i],y[j].x[i])))));(out->x[i]=sum)});inverse(out,r)}")
PRODUCT = "{for(i=0,_,(i<N),++i,(out->x[i]=mul(a->x[i],c->x[i])));inverse(out,r)}"
MASK = ("for(i=0,_,(i<L),++i,{for(j=0,_,(j<N),++j,{k=((N*i)+j);"
        "y=((w->lo[k]-BETA)+(int32_t)w->trial.offsets[k]);(w->trial.z[k]=y);"
        "(w->trial.y[i].x[j]=reduce(y))});ntt(&w->trial.y[i],&key->root)})")
ROW = ("for(i=0,_,(i<K),++i,{dot(&w->trial.w[i],key->a[i],w->trial.y,&key->root);"
       "for(j=0,_,(j<N),++j,put_field((w->hash+64),((N*i)+j),HIGH_BITS,high(w->trial.w[i].x[j])))})")
TAIL = [
    "(full&=challenge(w->trial.stream,&w->trial.c))", "ntt(&w->trial.c,&key->root)",
    "for(i=0,_,(i<L),++i,{product(&w->trial.tmp,&key->s1[i],&w->trial.c,&key->root);"
    "for(j=0,_,(j<N),++j,(w->trial.z[((N*i)+j)]+=center(w->trial.tmp.x[j])))})",
    "for(i=0,_,(i<K),++i,{product(&w->trial.tmp,&key->s2[i],&w->trial.c,&key->root);"
    "for(j=0,_,(j<N),++j,(w->trial.r[((N*i)+j)]=((int32_t)w->trial.w[i].x[j]-center(w->trial.tmp.x[j]))));"
    "product(&w->trial.tmp,&key->t0[i],&w->trial.c,&key->root);"
    "for(j=0,_,(j<N),++j,(w->trial.v[((N*i)+j)]=center(w->trial.tmp.x[j])))})",
    "ok=finish_trial(w->trial.z,w->lo,span,w->trial.r,w->trial.v,(w->trial.sig+SEED),w->trial.visits)",
    "return(select(full,(int)ok,LP_ERROR))"
]


class Poly(Loops):
    def expr(self, node):
        if kind(node) == "ArraySubscriptExpr":
            name = shape(node)
            operands = {"r->x[++m]": "root", "r->x[--m]": "root", "p->x[j]": "x",
                        "p->x[(j+len)]": "y", "row[j].x[i]": "x", "y[j].x[i]": "y",
                        "a->x[i]": "x", "c->x[i]": "y", "w->trial.w[i].x[j]": "x",
                        "w->trial.tmp.x[j]": "tmp", "w->lo[k]": "lo", "w->trial.offsets[k]": "offset"}
            require(ctype(node) == ("i32" if name == "w->lo[k]" else "u32"), "array type")
            return operands[name]
        if kind(node) == "CallExpr":
            f, *args = children(node)
            name = callee(f)
            arity, arg, ret = {"mul": (2, "u32", "u32"), "subtract_q": (1, "u32", "u32"),
                               "reduce": (1, "i32", "u32"), "center": (1, "u32", "i32")}[name]
            require([ctype(a) for a in args] == [arg]*arity and ctype(node) == ret, "call type")
            return "(" + name + " " + " ".join(map(self.expr, args)) + ")"
        return super().expr(node)


def extract(unit):
    tr = Poly(unit)
    tr.locals = {}
    for decl in unit:
        if kind(decl) == "EnumDecl":
            for item in children(decl):
                if item.get("name") in {"K", "L", "BETA"}:
                    val, = children(item)
                    require(kind(val) == "ConstantExpr" and ctype(item) == "i32", "parameter")
                    tr.enums[item["name"]] = val["value"]
    require(tr.enums["N"] == "256", "polynomial size")

    def checked(name, args, code):
        block = body(unit, name, args)
        if code is not None:
            require(shape(block) == code, "changed " + name)
        for node in walk(block):
            if kind(node) == "VarDecl" and node["name"] in {"a", "u", "v", "i", "j", "b", "x", "sum", "y"}:
                t = "i32" if node["name"] == "y" else "u32"
                require(ctype(node) == t, "local " + node["name"])
                tr.locals[node["id"]] = (node["name"], t)
        return block

    def rhs(node):
        return tr.expr(children(node)[-1])

    def loop(node):
        return children(node)[-1]

    def pair(node, name):
        block = loop(children(loop(children(node)[1]))[0])
        root, inner = children(block)
        locals_, first, second = children(loop(inner))
        u, v = children(locals_)
        return f"""def {name} (root x y : Nat) : Nat × Nat :=
  let a := {rhs(children(root)[0])}
  let u := {rhs(u)}
  let v := {rhs(v)}
  ({rhs(first)}, {rhs(second)})"""

    roots = checked("roots", "r", ROOTS)
    forward = checked("ntt", "p r", NTT)
    inverse = checked("inverse", "p r", INVERSE)
    dot = checked("dot", "out row y r", DOT)
    product = checked("product", "out a c r", PRODUCT)
    attempt = children(checked("attempt", "key span w", None))
    require(shape(attempt[1]) == MASK and shape(attempt[3]) == ROW and
            list(map(shape, attempt[5:])) == TAIL, "attempt coefficient loops")
    _, rev, _, power = children(loop(children(roots)[1]))
    step = loop(children(loop(children(dot)[0]))[1])
    k, y, _, store = children(loop(children(loop(attempt[1]))[0]))
    z = loop(children(loop(attempt[7]))[1])
    require(ctype(z) == ctype(children(z)[1]) == "i32" and
            ctype({"type": z["computeResultType"]}) == "i32", "signed z addition")
    _, r, _, v = children(loop(attempt[8]))
    shared = f"""def reverseStep (i b j : Nat) := {rhs(loop(rev))}
def powerStep (x : Nat) := {rhs(power)}

{pair(forward, 'forwardPair')}

{pair(inverse, 'inversePair')}

def scale (x : Nat) := {rhs(loop(children(inverse)[2]))}
def accumulate (sum x y : Nat) := {rhs(step)}
def point (x y : Nat) := {rhs(loop(children(product)[0]))}

def index (i j : Nat) := {rhs(children(k)[0])}
def liftMask (y : Int) := {rhs(store)}
def response (y : Int) (tmp : Nat) := y + {rhs(z)}
def residual (x tmp : Nat) := {rhs(loop(r))}
def adjustment (tmp : Nat) := {rhs(loop(v))}"""
    return shared, (tr.enums["L"], tr.enums["K"], rhs(children(y)[0]))


def generate(clang):
    for name, pin in PINS.items():
        require(sha256((ROOT/"reference"/name).read_bytes()).hexdigest() == pin, "source pin " + name)
    a, (l, k, y) = extract(ast(clang, 44))
    b, (ll, kk, yy) = extract(ast(clang, 65))
    require(a == b and (l, k, ll, kk) == ("4", "4", "5", "6"), "mode geometry")
    return f"""import ScalarSource

/- Generated by tests/source_poly.py. Array iteration is interpreted separately. -/
namespace LatticePost.Reference.CSource.Polynomial
open CValue

{a}

def mask44 (lo : Int) (offset : Nat) := {y}
def mask65 (lo : Int) (offset : Nat) := {yy}

end LatticePost.Reference.CSource.Polynomial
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
        require(text == TARGET.read_text(), "stale polynomial expressions")
    print("Matched polynomial operations and attempt coefficient loops in both modes.")
