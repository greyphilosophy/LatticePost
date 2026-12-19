"""Compare both finish_trial builds with Lean and explicit sparse byte lists."""
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from writer_path import instrument as observe_writer

HERE = Path(__file__).resolve().parent
Q = 8380417


@dataclass(frozen=True)
class Mode:
    level: int
    count: int
    bits: int
    rows: int
    cap: int
    gamma: int
    beta: int

    @property
    def size(self):
        return self.count*self.bits//8 + self.cap + self.rows


def examples(m):
    n, edge = 256*m.rows, m.gamma-m.beta
    center = 1 << (m.bits-1)
    limit = center-m.beta-1
    response = [(13*i+7) % 64-32 for i in range(m.count)]

    def case(name, positions=(), *, reject=False, special=None, guard=None):
        marks = sorted(positions)
        r, v = [0]*n, [0]*n
        for i in marks:
            # All three pairs pass both strict checks and change the high part.
            r[i], v[i] = [(edge-1, m.beta+2), (1-edge, -m.beta-2),
                          (Q+edge-1, m.beta+2)][i % 3]
        if special is not None:
            r[-1], v[-1] = special
        width, lo, z = 64, [-32]*m.count, response.copy()
        if guard is not None:
            width = 1
            z[-1] = guard
            lo = z.copy()
        line = " ".join(map(str, [width, *lo, *z, *r, *v])) + "\n"
        if reject or len(marks) > m.cap:
            return name, line, bytes(1+m.size)
        # Construct the expected wire representation directly from the
        # chosen positions, independently of masked scans or high arithmetic.
        packed = sum((center-x) << (m.bits*i) for i, x in enumerate(z))
        slots = bytes(i % 256 for i in marks) + bytes(m.cap-len(marks))
        stops = bytes(sum(i < row*256 for i in marks) for row in range(1, m.rows+1))
        return name, line, b"\x01"+packed.to_bytes(m.count*m.bits//8, "little")+slots+stops

    yield case("empty")
    yield case("first", [0])
    yield case("last", [n-1])
    yield case("row seams", [256*j+k for j in range(m.rows) for k in (0, 255)])
    yield case("empty rows", [0, 1, 255, n-1])
    for weight in (m.cap-1, m.cap, m.cap+1, 255, 256, 257, n):
        yield case(f"weight {weight}", ((i*509) % n for i in range(weight)))
    for sign in (-1, 1):
        yield case(f"response limit {sign}", [0, 256, n-1], guard=sign*limit)
        yield case(f"response beyond {sign}", [0, n-1], guard=sign*(limit+1), reject=True)
        yield case(f"low inside {sign}", [1], special=(sign*(edge-1), 0))
        yield case(f"low boundary {sign}", [1], special=(sign*edge, 0), reject=True)
        yield case(f"v inside {sign}", [255], special=(0, sign*(m.gamma-1)))
        yield case(f"v boundary {sign}", [255], special=(0, sign*m.gamma), reject=True)
    yield case("lower reduction endpoint", [1], special=(-Q, 0))
    yield case("upper reduction endpoint", [1], special=(2*Q-1, 0))


def instrument():
    text = observe_writer()
    changes = {
        "out[i] = 0;": "observed_set(out+i, 0);",
        "out[Z_BYTES+j] |= (uint8_t)(i & (0u - take));":
            "observed_or(out+Z_BYTES+j, (uint8_t)(i & (0u - take)));",
        "out[Z_BYTES+OMEGA+i/N] = (uint8_t)weight;":
            "observed_set(out+Z_BYTES+OMEGA+i/N, (uint8_t)weight);",
        "out[i] &= (uint8_t)(0u - ok);": "observed_and(out+i, (uint8_t)(0u - ok));",
    }
    for site, replacement in changes.items():
        if text.count(site) != 1:
            raise ValueError(f"Review suffix operation {site}")
        text = text.replace(site, replacement)
    return text


class HintPath(unittest.TestCase):
    def check_mode(self, m):
        cases = list(examples(m))
        payload = "".join(s for _, s, _ in cases).encode("ascii")
        flags = ["-O2", "-Wall", "-Wextra", "-Werror", "-Wconversion", "-Wsign-conversion"]
        if os.environ.get("LP_SANITIZE") == "1":
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                      "-fno-omit-frame-pointer", "-no-pie"]
        with TemporaryDirectory() as tmp:
            binary = Path(tmp) / "hints"
            root = Path(tmp)
            command = [os.environ.get("CC", "cc"), "-std=c11", *flags,
                       f"-DLP_ML_DSA={m.level}", HERE/"hint_path.c", "-o", binary]
            subprocess.run(command, check=True)
            c = subprocess.check_output([binary], input=payload)
            (root/"observed.h").write_text(instrument())
            subprocess.run(command[:1] + ["-DRECORD_HINTS", "-I", root, "-I",
                                         HERE.parent/"reference"] + command[1:], check=True)
            self.assertEqual(subprocess.check_output([binary], input=payload, cwd=root), c)
            lean = subprocess.check_output(["lean", "-s", "65536", "-DwarningAsError=true",
                                            "--run", HERE/"HintCases.lean", str(m.level),
                                            root/"lean-hints.bin"], input=payload)
            # Clear, three read/write pairs per field, a full slot scan
            # and endpoint per coefficient, then one masking pair per byte.
            events = 3*m.size + 6*m.count + 256*m.rows*(2*m.cap+1)
            observed = (root/"hints.bin").read_bytes()
            model = (root/"lean-hints.bin").read_bytes()
            self.assertEqual(len(observed), len(cases)*events*4)
            self.assertEqual(len(observed), len(model))
            if observed != model:
                pos = next(j for j, (x, y) in enumerate(zip(observed, model)) if x != y)
                case, offset = divmod(pos//4, events)
                self.fail(f"Mode {m.level} {cases[case][0]} differs at suffix event {offset}")
        size = 1+m.size
        self.assertEqual(len(c), len(cases)*size)
        self.assertEqual(len(lean), len(c))
        for i, (name, _, expected) in enumerate(cases):
            with self.subTest(mode=m.level, case=name):
                segment = slice(i*size, (i+1)*size)
                self.assertEqual(c[segment], expected)
                self.assertEqual(lean[segment], expected)

    def test_44(self):
        self.check_mode(Mode(44, 1024, 18, 4, 80, 95232, 78))

    def test_65(self):
        self.check_mode(Mode(65, 1280, 20, 6, 55, 261888, 196))


if __name__ == "__main__":
    unittest.main()
