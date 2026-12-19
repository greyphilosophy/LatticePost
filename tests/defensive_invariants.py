"""Check hand-written integer and bit-vector contracts for the reference.

Run on Linux with Python 3 and libz3. No network, keys or signing required.
Use --emit DIR for self-contained SMT-LIB obligations and their labels.
The source pins force re-review after an implementation change. They are
not an automated translation of C or a compiler correctness argument.
"""
import argparse
import ctypes as ct
import ctypes.util
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PINS = {
    "latticepost.c": "15a1511fb3f4c85e932fc62a61c76ad632a562a1878b9bb011581b8010563fcc",
    "latticepost.h": "a88f574eabb3f1b8fe36f4c8a05ece3dfee8e59ff1511e2ebeba96f152476ca2",
    "params.h": "f3ff8727038436003abfd35d496612d9109aa08abb5cc87dd95adb41dbdf7aca",
    "checks.h": "cc379db76e28ea69f3cf6bb55775d4014d764dc960059cfbe25f8e526aacce5c",
}
U32 = 1 << 32
U64 = 1 << 64


def required(p, msg):
    if not p:
        raise ValueError(msg)


class Solver:
    def __init__(self):
        z = ct.CDLL(ctypes.util.find_library("z3") or "libz3.so.4")
        ptr, string = ct.c_void_p, ct.c_char_p
        for name, ret, args in [
                ("Z3_get_full_version", string, []), ("Z3_mk_config", ptr, []),
                ("Z3_del_config", None, [ptr]), ("Z3_mk_context", ptr, [ptr]),
                ("Z3_del_context", None, [ptr]), ("Z3_eval_smtlib2_string", string, [ptr, string])]:
            fn = getattr(z, name)
            fn.restype, fn.argtypes = ret, args
        self.z = z
        print("Z3", z.Z3_get_full_version().decode())

    def run(self, text):
        cfg = self.z.Z3_mk_config()
        ctx = self.z.Z3_mk_context(cfg)
        self.z.Z3_del_config(cfg)
        try:
            answer = self.z.Z3_eval_smtlib2_string(ctx, text.encode()).decode().splitlines()
            return [line.strip() for line in answer if line.strip()]
        finally:
            self.z.Z3_del_context(ctx)


class Checks:
    def __init__(self, logic):
        self.out = ["(set-option :timeout 15000)", f"(set-logic {logic})"]
        self.labels = []

    def lemma(self, name, declarations, premises, conclusion):
        required(name not in self.labels, "duplicate obligation")
        self.labels.append(name)
        self.out.extend([f"; {name}", "(push 1)", declarations, f"(assert {premises})",
                         "(check-sat)", f"(assert (not {conclusion}))", "(check-sat)", "(pop 1)"])

    def prove(self, solver, filename, dest):
        source = "\n".join(self.out)+"\n"
        if dest:
            dest.mkdir(parents=True, exist_ok=True)
            (dest/filename).write_text(source)
        answers = solver.run(source)
        required(len(answers) == 2*len(self.labels), "solver returned unexpected output")
        for i, name in enumerate(self.labels):
            pair = answers[2*i:2*i+2]
            required(pair == ["sat", "unsat"], f"obligation {name} was not certified, {pair}")
        print(filename, len(self.labels), "nonempty domains and valid implications")


def ints(*names):
    return "\n".join(f"(declare-const {x} Int)" for x in names)


def profile(c, mode, z, beta, max_z, radix):
    w = max_z//(radix//2)
    s = w+2*beta
    reciprocal, slack = divmod(U32, s)
    cutoff = reciprocal*s
    required(1 < s < U32 and 0 < reciprocal < U32 and cutoff <= U32, "reciprocal")
    required((U32-1)*reciprocal < U64 and 0 <= slack < s, "product range")
    required(z in (1024, 1280) and max_z+2*beta < 2**31, "profile range")
    label = f"mode {mode} radix {radix}"
    # g and tail are the two halves of the widened product. A distinct
    # quotient certificate avoids any assumption about the C division result.
    c.lemma(label+" reciprocal", ints("x", "g", "tail")+f"""
(define-fun r () Int (- x (* g {s})))
(define-fun corrected () Int (ite (>= r {s}) (- r {s}) r))""",
            f"""(and (<= 0 x) (< x {U32}) (<= 0 tail) (< tail {U32})
                 (= (* x {reciprocal}) (+ (* g {U32}) tail)))""",
            f"""(and (<= 0 g) (< g {U32}) (<= (* g {s}) x)
                 (< r {2*s}) (<= 0 corrected) (< corrected {s})
                 (= x (+ (* {s} (+ g (ite (>= r {s}) 1 0))) corrected)))""")
    # The recovery division is specified by the quotient and remainder
    # inequalities. Every accepted coefficient in a bin must recover its digit.
    half = radix//2
    c.lemma(label+" digit", ints("d", "t")+f"""
(define-fun u () Int (- d {half}))
(define-fun lo () Int (+ (* u {w}) (ite (>= u 0) 1 0)))
(define-fun v () Int (+ lo t))
(define-fun mag () Int (ite (< v 0) (- v) v))
(define-fun bin () Int (ite (> v 0) (- d {half}) (- {half-1} d)))""",
            f"(and (<= 0 d) (< d {radix}) (<= 0 t) (< t {w}))",
            f"""(and (<= 1 mag) (<= mag {half*w}) (<= mag {max_z})
                (<= 0 bin) (< bin {half}) (<= (* bin {w}) (- mag 1))
                (< (- mag 1) (* (+ bin 1) {w}))
                (= d (ite (> v 0) (+ {half} bin) (- {half-1} bin))))""")


def arithmetic():
    c = Checks("QF_LIA")
    for mode, z, beta, max_z in [(44, 1024, 78, 130993), (65, 1280, 196, 524091)]:
        for radix in [*range(2, 65, 2), 512]:
            profile(c, mode, z, beta, max_z, radix)
        # i words processed, skipped unusable words, kept accepted words.
        c.lemma(f"{mode} every visited destination", ints("i", "j")+f"""
(define-fun first () Int (ite (< i {z}) 0 (+ (- i {z}) 1)))""",
                f"""(and (<= 0 i) (< i {z+45}) (<= first j) (<= j i) (<= j 45))""",
                f"""(and (<= 0 (- i j)) (< (- i j) {z})
                         (< (+ (* 4 i) 3) {4*(z+45)}) (<= 0 first) (<= first 45))""")
        c.lemma(f"{mode} selected destination", ints("i", "skipped")+f"""
(define-fun kept () Int (- i skipped))
(define-fun first () Int (ite (< i {z}) 0 (+ (- i {z}) 1)))""",
                f"(and (<= 0 i) (< i {z+45}) (<= 0 skipped) (<= skipped i))",
                f"""(and (= (and (< kept {z}) (<= skipped 45)) (and (<= first skipped) (<= skipped 45)))
                         (<= 0 kept) (<= (+ skipped 1) {z+45}))""")
        # Project the inner scan onto a fixed output k. Only j=i-k can
        # reach k. The masked write has the effect of assignment when
        # the unused entries are zero. Successful prefixes keep this invariant.
        c.lemma(f"{mode} projected loop invariant",
                ints("i", "skipped", "k", "old", "v")+f"""
(declare-const take Bool)
(define-fun kept () Int (- i skipped))
(define-fun j () Int (- i k))
(define-fun first () Int (ite (< i {z}) 0 (+ (- i {z}) 1)))
(define-fun visit () Bool (and (<= first j) (<= j i) (<= j 45)))
(define-fun hit () Bool (and take visit (= j skipped)))
(define-fun skipped2 () Int (+ skipped (ite take 0 1)))
(define-fun kept2 () Int (- (+ i 1) skipped2))
(define-fun next () Int (ite hit v old))""",
                f"""(and (<= 0 i) (< i {z+45}) (<= 0 k) (< k {z}) (<= 0 skipped)
                          (<= skipped i) (<= skipped 45) (=> (>= k kept) (= old 0)))""",
                """(and (= hit (and take (= k kept))) (=> hit (= old 0))
                         (= kept2 (+ kept (ite take 1 0)))
                         (=> (< k kept) (= next old)) (=> (>= k kept2) (= next 0))
                         (=> (and take (= k kept)) (= next v))
                         (=> (> skipped2 45) (not take)))""")
        c.lemma(f"{mode} short draw remains short", ints("i", "skipped", "skipped2"),
                f"""(and (<= 46 skipped) (<= skipped i) (< i {z+45})
                         (<= skipped skipped2) (<= skipped2 {z+45}))""",
                f"(< (- {z+45} skipped2) {z})")
        c.lemma(f"{mode} completion predicate", ints("skipped"),
                f"(and (<= 0 skipped) (<= skipped {z+45}))",
                f"(= (<= skipped 45) (>= (- {z+45} skipped) {z}))")
        tau = 39 if mode == 44 else 49
        c.lemma(f"{mode} challenge count and indices", ints("n", "j")+f"""
(define-fun i () Int (+ {256-tau} n))
(define-fun take () Bool (and (< n {tau}) (<= j i)))""",
                f"(and (<= 0 n) (<= n {tau}) (<= 0 j) (< j 256))",
                f"""(and (< n 64) (<= 0 i) (<= i 256) (=> take (< i 256))
                        (<= (+ n (ite take 1 0)) {tau}) (=> (= n {tau}) (not take)))""")
    c.lemma("positive budget step", ints("left", "cap", "spent", "initial"),
            f"""(and (< 0 left) (< left {U64}) (< 0 cap) (< cap {U64}) (<= 0 spent)
                 (= (+ left spent) initial) (< initial {U64}))""",
            """(and (<= 0 (- left 1)) (<= 0 (- cap 1)) (< (- left 1) left)
                    (< (- cap 1) cap) (= (+ (- left 1) (+ spent 1)) initial)
                    (<= (+ spent 1) initial))""")
    return c


def bit_operations():
    c = Checks("QF_BV")
    v = "(_ BitVec 32)"
    defs = f"""(declare-const old {v})
(declare-const prev {v})
(declare-const sign {v})
(declare-const i {v})
(declare-const j {v})
(declare-const k {v})
(declare-const take Bool)
(define-fun mask ((b Bool)) {v} (bvneg (ite b (_ bv1 32) (_ bv0 32))))
(define-fun store ((x {v}) (y {v}) (m {v})) {v}
    (bvor (bvand x (bvnot m)) (bvand y m)))
(define-fun mi () Bool (and take (= i k)))
(define-fun mj () Bool (and take (= j k)))"""
    c.lemma("ordered writes including equal positions", defs, "true",
            """(= (store (store old prev (mask mi)) sign (mask mj))
                 (ite mj sign (ite mi prev old)))""")
    c.lemma("OR of masked value", defs, "true",
            "(= (bvor old (bvand prev (mask mj))) (ite mj (bvor old prev) old))")
    c.lemma("cleared or released byte", defs, "true",
            """(= ((_ extract 7 0) (bvand old (mask take)))
                  (ite take ((_ extract 7 0) old) (_ bv0 8)))""")
    for bits in (3, 4, 6, 10, 13, 18, 20):
        for skip in sorted({(n*bits) % 8 for n in range(8)}):
            need = (bits+skip+7)//8
            required(1 <= need <= 3, "byte window")
            mask = (1 << bits)-1
            # Replace just this field in a general window. The actual OR packer
            # starts from zeros. Consecutive field ranges are disjoint.
            c.lemma(f"little endian field {bits} offset {skip}", f"""(declare-const w {v})
(declare-const x {v})
(define-fun field () {v} (_ bv{mask << skip} 32))
(define-fun inserted () {v} (bvor (bvand w (bvnot field)) (bvshl x (_ bv{skip} 32))))
(define-fun loaded () {v} (bvand inserted (_ bv{(1 << (8*need))-1} 32)))""",
                    f"(bvule x (_ bv{mask} 32))",
                    f"""(and (= x (bvand (bvlshr loaded (_ bv{skip} 32)) (_ bv{mask} 32)))
                         (= (bvand w (bvnot field)) (bvand inserted (bvnot field))))""")
    return c


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    for name, expected in PINS.items():
        digest = sha256((ROOT/"reference"/name).read_bytes()).hexdigest()
        required(digest == expected, "Recheck the contracts after source change in "+name)
    solver = Solver()
    for checks, filename in [(arithmetic(), "integer.smt2"), (bit_operations(), "bits.smt2")]:
        checks.prove(solver, filename, args.emit)
    print("All checked model obligations passed.")
