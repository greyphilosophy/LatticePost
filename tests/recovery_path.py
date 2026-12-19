"""Compare C lp_recover with executable Lean on public synthetic responses.

This tests the wrapper, including provider failures. No synthetic response is
claimed to be an authentic signature. See wire_interface.py for real EVP checks.
"""
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

from reference import DSA44, DSA65, bits, capacity, LABEL, LABEL44
from wide_profiles import RADICES, tag

HERE = Path(__file__).resolve().parent
REF = HERE.parent / "reference"


def packet(d, k, special=None):
    msg = bytes((13*j+7) % 256 for j in range(capacity(k, d)))
    span = d.limit // (k//2)
    v = int.from_bytes(msg, "little")
    zs = []
    for j in range(256*d.l):
        v, digit = divmod(v, k)
        u = digit - k//2
        zs.append(u*span + (u >= 0) + (span-1 if j % 2 else 0))
    if special == "zero":
        zs[-1] = 0
    elif special == "outside":
        zs[0] = span*(k//2)+1
    elif special == "overflow":
        zs = [span*(k//2)] * len(zs)
    packed = bits([(1 << (d.bits-1))-z for z in zs], d.bits)
    return msg, bytes(range(d.seed)) + packed.ljust(d.suffix, b'\x00')


def cases(d):
    public = 32+320*d.k
    label = LABEL44 if d.level == 44 else LABEL

    def add(name, msg, sig, t=1, *, missing=0, key=1, ctx=1, init=1, verify=1,
            pklen=public, length=None, status=1, route="KAIVCDFW"):
        length = len(msg) if length is None else length
        header = struct.pack("<7BHH", d.level, t, missing, key, ctx, init+1, verify+1, pklen, length)
        out = "-" if missing == 3 else (msg if status == 1 else bytes(length)).hex()
        frame = (label + bytes([t]) + msg).hex()
        return name, header + sig, f"{status}|{out}|{route.replace('V', 'V'+frame)}|"

    for k in RADICES:
        yield add(f"profile-{k}", *packet(d, k), tag(k))
    for special in ("zero", "outside", "overflow"):
        yield add(special, *packet(d, 6, special), 6, status=0, route="W")
    msg, sig = packet(d, 2)
    for name, kw in [
        ("null-key", dict(missing=1)), ("null-signature", dict(missing=2)),
        ("null-output", dict(missing=3)), ("unknown", dict(t=4)),
        ("empty", dict(length=0)), ("short-message", dict(length=len(msg)-1)),
        ("long-message", dict(length=len(msg)+1)), ("short-key", dict(pklen=public-1)),
        ("long-key", dict(pklen=public+1)), ("short-signature", dict(sig=sig[:-1])),
        ("long-signature", dict(sig=sig+b'!')),
    ]:
        yield add(name, msg, kw.pop("sig", sig), status=0, route="", **kw)
    for key, ctx in [(0, 1), (1, 0), (0, 0)]:
        yield add(f"setup-{key}-{ctx}", msg, sig, key=key, ctx=ctx, status=-2, route="KADFW")
    for code in (0, -1, 2):
        yield add(f"init-{code}", msg, sig, init=code, status=-2, route="KAIDFW")
        yield add(f"verify-{code}", msg, sig, verify=code, status=0 if code == 0 else -2,
                  route="KAIVDFW")


def instrument():
    # Only wrap the five pure conditions. Preserve short-circuit evaluation.
    source = (REF/"latticepost.c").read_text()
    start = source.index("static int decode(")
    end = source.index("static void frame(", start)
    body = source[start:end]
    for site, expr in [("n", "z < 0"), ("z", "!mag"), ("x", "mag > (k/2)*span"),
                       ("p", "z > 0"), ("o", "if (carry)")]:
        if body.count(expr) != 1:
            raise ValueError(f"Review decoder observation {site}")
        replacement = "if (observe('o', carry != 0))" if site == "o" else f"observe('{site}', {expr})"
        body = body.replace(expr, replacement)
    return source[:start] + body + source[end:]


def records(cmd):
    result = subprocess.run(cmd, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise RuntimeError(f"{cmd[0]} exited {result.returncode}\n{result.stdout[-1200:]}")
    return result.stdout.splitlines()


class RecoveryPath(unittest.TestCase):
    def check_mode(self, d):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            all_cases = list(cases(d))
            paths = []
            for name, data, _ in all_cases:
                path = root / name
                path.write_bytes(data)
                paths.append(path)
            model = records(["lean", "-s", "65536", "-DwarningAsError=true",
                             "--run", HERE/"RecoveryCases.lean", *paths])
            binary = root / "runner"
            cmd = [os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
                   f"-DLP_ML_DSA={d.level}", "-I", REF, HERE/"recovery_path.c", "-lcrypto",
                   "-o", binary]
            if os.environ.get("LP_SANITIZE") == "1":
                cmd[1:1] = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                            "-fno-omit-frame-pointer", "-no-pie"]
            subprocess.run(cmd, check=True)
            plain = records([binary, *paths])
            (root/"latticepost.c").write_text(instrument())
            subprocess.run(cmd[:1]+["-DOBSERVE", "-I", root]+cmd[1:], check=True)
            observed = records([binary, *paths])
            for (name, _, expected), c, trace, lean in zip(all_cases, plain, observed, model, strict=True):
                with self.subTest(mode=d.level, case=name):
                    self.assertEqual(c, expected)
                    self.assertEqual(trace.rsplit("|", 1)[0]+"|", c)
                    self.assertEqual(trace, lean)
                    ds = trace.rsplit("|", 1)[1]
                    if name.startswith("profile-"):
                        self.assertEqual(len(ds), 5*256*d.l)
                    elif name in {"zero", "outside", "overflow"}:
                        self.assertEqual(ds[-1], {"zero": "Z", "outside": "X", "overflow": "O"}[name])

    def test_44(self):
        self.check_mode(DSA44)

    def test_65(self):
        self.check_mode(DSA65)


if __name__ == "__main__":
    unittest.main()
