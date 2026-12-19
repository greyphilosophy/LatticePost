"""Compare both compiled attempt() paths with Lean and direct field evaluation."""
import hashlib
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
Q, N = 8380417, 256
ROOTS = [pow(1753, int(f"{j:08b}"[::-1], 2), Q) for j in range(N)]
POINTS = [1753*r*r % Q for r in ROOTS]
# Dense evaluation and interpolation matrices use no butterfly stages.
EVAL = [[pow(p, j, Q) for j in range(N)] for p in POINTS]
INVERT = [[pow(p, -j, Q)*pow(N, -1, Q) % Q for p in POINTS] for j in range(N)]


def transform(v, table=EVAL):
    return [sum(a*b for a, b in zip(row, v)) % Q for row in table]


def center(x):
    return (x+Q//2) % Q-Q//2


def challenge(seed, tau):
    tape = hashlib.shake_256(seed).digest(256)
    signs = int.from_bytes(tape[:8], "little")
    c, i = [0]*N, N-tau
    for j in tape[8:]:
        if j <= i:
            c[i], c[j] = c[j], 1-2*(signs & 1)
            i, signs = i+1, signs >> 1
            if i == N:
                return c
    raise ValueError("incomplete public fixture")


def times(s, c):
    # Schoolbook signed multiplication modulo X^256+1.
    out = [0]*N
    for i, sign in enumerate(c):
        if sign:
            for j, value in enumerate(s):
                out[(i+j) % N] += (-sign if i+j >= N else sign)*value
    return list(map(center, out))


def pack(xs, bits):
    return sum(x << (bits*i) for i, x in enumerate(xs)).to_bytes(len(xs)*bits//8, "little")


def flatten(rows):
    return [x for row in rows for x in row]


def sample(mode, case):
    l, k, tau, eta, bits, digits, cap, seed_size = (
        (4, 4, 39, 2, 18, 44, 80, 32) if mode == 44 else (5, 6, 49, 4, 20, 16, 55, 48))
    beta, gamma, half = tau*eta, (Q-1)//(2*digits), 1 << (bits-1)
    width = half-beta-1
    rng = random.Random(f"public polynomial fixture {mode} {case}")

    def high(x):
        return ((x % Q+gamma-1)//(2*gamma)) % digits

    def short(n, b):
        return [[rng.randint(-b, b) for _ in range(N)] for _ in range(n)]

    lo = [1 if i % 2 else -width for i in range(l*N)]
    offsets = [rng.randrange(2*beta, width) for _ in lo]
    matrix = [[[rng.randrange(Q) for _ in range(N)] for _ in range(l)] for _ in range(k)]
    s1, s2, t0 = short(l, eta), short(k, eta), short(k, 4095)
    if case == "zero":
        matrix = [[[0]*N for _ in range(l)] for _ in range(k)]
        s1, s2, t0 = short(l, 0), short(k, 0), short(k, 0)
        offsets = [beta]*len(lo)
    elif case == "edges":
        matrix[0][0] = [0, 1, Q//2, Q//2+1, Q-1, Q-2, 0, Q-1]*32
        offsets[0], offsets[-1] = 0, width+2*beta-1
    y = [b-beta+x for b, x in zip(lo, offsets)]
    yhat = [transform(y[i:i+N]) for i in range(0, len(y), N)]
    if case == "hints":
        # Place eight coefficients per row just inside the strict bound.
        s2, t0 = short(k, 0), short(k, 350)
        for r, row in enumerate(matrix):
            target = transform([gamma-beta-1 if j % 32 == r else 0 for j in range(N)])
            for j in range(N):
                rest = sum(row[b][j]*yhat[b][j] for b in range(1, l))
                row[0][j] = (target[j]-rest)*pow(yhat[0][j], -1, Q) % Q
    rows = flatten(transform([sum(row[b][j]*yhat[b][j] for b in range(l)) % Q
                              for j in range(N)], INVERT) for row in matrix)
    commitment = pack(list(map(high, rows)), 6 if mode == 44 else 4)
    seed = hashlib.shake_256(bytes(range(64))+commitment).digest(seed_size)
    c = challenge(seed, tau)
    z = [a+b for a, b in zip(y, flatten(times(s, c) for s in s1))]
    r = [a-b for a, b in zip(rows, flatten(times(s, c) for s in s2))]
    v = flatten(times(s, c) for s in t0)
    marks = [j for j, (a, b) in enumerate(zip(r, v)) if high(a+b) != high(a)]
    ok = (all(b <= a < b+width and abs(a) <= width for a, b in zip(z, lo))
          and all(abs(center(a-high(a)*2*gamma)) < gamma-beta for a in r)
          and all(abs(a) < gamma for a in v) and len(marks) <= cap)
    if ok:
        stops = bytes(sum(j < i*N for j in marks) for i in range(1, k+1))
        suffix = (pack([half-a for a in z], bits) + bytes(j % N for j in marks)
                  + bytes(cap-len(marks)) + stops)
    else:
        suffix = bytes(len(z)*bits//8+cap+k)
    a, b = matrix[0][:2]
    expected = {
        "roots": ROOTS, "forward": transform(a), "inverse": transform(a, INVERT),
        "product": transform([u*t % Q for u, t in zip(a, b)], INVERT),
        "mask transform": flatten(yhat), "matrix rows": rows, "challenge": transform(c),
        "response": z, "residual": r, "adjustment": v, "status": [int(ok)],
        "suffix": list(suffix), "commitment": list(commitment),
    }
    inputs = lo+offsets+flatten(flatten(matrix))+flatten(s1+s2+t0)
    return inputs, [x % Q for x in c], expected, list(seed), len(marks)


def line(xs):
    return (" ".join(map(str, xs))+"\n").encode("ascii")


class PolynomialPath(unittest.TestCase):
    def compare(self, mode):
        flags = ["-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-Wconversion", "-Wsign-conversion"]
        if os.environ.get("LP_SANITIZE") == "1":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                      "-fno-omit-frame-pointer", "-no-pie"]
        cases = {name: sample(mode, name) for name in ("zero", "dense", "edges", "hints")}
        payload = b"".join(line(xs+c) for xs, c, *_ in cases.values())
        lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                       "--run", HERE/"PolyCases.lean", str(mode)], input=payload)
        outputs = lean.splitlines()
        self.assertEqual(len(outputs), len(cases))
        with TemporaryDirectory() as tmp:
            binary = Path(tmp)/"polynomials"
            subprocess.run([os.environ.get("CC", "cc"), *flags, f"-DLP_ML_DSA={mode}",
                            HERE/"poly_path.c", "-lcrypto", "-o", binary], check=True)
            for (name, (xs, _, expected, seed, marks)), result in zip(cases.items(), outputs):
                with self.subTest(mode=mode, case=name):
                    if name in ("zero", "hints"):
                        self.assertEqual(expected["status"], [1])
                    if name == "hints":
                        self.assertGreater(marks, 0)
                    if name == "edges":
                        self.assertEqual(expected["status"], [0])
                    compiled = subprocess.check_output([binary], input=line(xs))
                    actual, model = list(map(int, compiled.split())), list(map(int, result.split()))
                    start = 0
                    for label, values in expected.items():
                        end = start+len(values)
                        self.assertEqual(actual[start:end], values, f"C {label}")
                        self.assertEqual(model[start:end], values, f"Lean {label}")
                        start = end
                    self.assertEqual(len(model), start)
                    self.assertEqual(actual[start:], seed, "C SHAKE seed")

    def test_44(self):
        self.compare(44)

    def test_65(self):
        self.compare(65)


if __name__ == "__main__":
    unittest.main()
