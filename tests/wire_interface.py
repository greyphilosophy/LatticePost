"""Run via sh proofs/check.sh --wire. Compare actual Lean, C and Python outputs."""
from collections import defaultdict
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from reference import LABEL, LABEL44, DSA44, DSA65, bits, fixture, capacity as payload_size
from wide_profiles import RADICES, capacity, tag

HERE = Path(__file__).resolve().parent


def pattern(n):
    return bytes((13*j+7) % 256 for j in range(n))


def records(cmd):
    data = defaultdict(list)
    for line in subprocess.check_output(cmd, text=True).splitlines():
        kind, number, value = line.split()
        data[kind].append((int(number), int(value) if kind in ("tag", "tag44") else bytes.fromhex(value)))
    return dict(data)


class WireInterface(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with TemporaryDirectory() as tmp:
            def build(src, level=65):
                binary = Path(tmp)/f"{src}-{level}"
                subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-Wall", "-Wextra",
                                "-Werror", "-O2", f"-DLP_ML_DSA={level}", HERE/(src+".c"), "-lcrypto",
                                "-o", binary], check=True)
                return binary

            cls.c = records([build("wire_reference")])
            cls.c44 = records([build("wire_reference", 44)])
            paths = []

            def packets(level, size, count):
                raw = subprocess.check_output([build("reference", level), "packets"])
                if len(raw) != count*size:
                    raise ValueError(f"Expected {count} tagged fixtures for ML-DSA-{level}")
                for start in range(0, len(raw), size):
                    path = Path(tmp)/f"fixture-{level}-{start}.bin"
                    path.write_bytes(raw[start:start+size])
                    paths.append(path)
                return [(raw[i], raw[i+1:i+size]) for i in range(0, len(raw), size)]

            cls.packets = packets(65, 3310, 4)
            cls.packets44 = packets(44, 2421, 5)
            cls.lean = records(["lean", "-s", "65536", "-DwarningAsError=true",
                                "--run", HERE/"WireVectors.lean", *paths])

    def test_ordinary_verification(self):
        self.check_ordinary(DSA65, LABEL, self.packets, (2, 4, 6, 16),
                            "308207b2300b0609608648016503040312038207a100")

    def test_ordinary_verification44(self):
        self.check_ordinary(DSA44, LABEL44, self.packets44, (2, 4, 6, 8, 10),
                            "30820532300b06096086480165030403110382052100")

    def check_ordinary(self, layout, label, packets, radices, der):
        # DER SubjectPublicKeyInfo for the selected ML-DSA OID, absent parameters.
        header = bytes.fromhex(der)
        _, pk, _ = fixture(layout)
        self.assertEqual(len(pk), 32+320*layout.k)
        with TemporaryDirectory() as tmp:
            key, msg, sig = (Path(tmp)/name for name in ("public.der", "frame", "sig"))

            def verify(public, message, signature, expected):
                key.write_bytes(header+public)
                msg.write_bytes(message)
                sig.write_bytes(signature)
                result = subprocess.run(
                    ["openssl", "pkeyutl", "-verify", "-rawin", "-pubin", "-keyform",
                     "DER", "-inkey", key, "-in", msg, "-sigfile", sig],
                    capture_output=True, text=True)
                self.assertEqual(result.returncode, 0 if expected else 1,
                                 result.stdout+result.stderr)

            for k, (t, signature) in zip(radices, packets, strict=True):
                with self.subTest(radix=k):
                    self.assertEqual(t, tag(k))
                    self.assertEqual(len(signature), layout.seed+layout.suffix)
                    # Supply the known message separately. No recovery or box check here.
                    payload = pattern(payload_size(k, layout))
                    framed = label+bytes([t])+payload
                    verify(pk, framed, signature, True)
                    verify(pk, payload, signature, False)
                    verify(pk, label+bytes([t ^ 3])+payload, signature, False)
                    verify(pk, framed[:-1]+bytes([framed[-1] ^ 1]), signature, False)
                    verify(pk, framed, bytes([signature[0] ^ 1])+signature[1:], False)
                    verify(bytes([pk[0] ^ 1])+pk[1:], framed, signature, False)

    def test_recall44(self):
        sizes = {tag(k): payload_size(k, DSA44) for k in RADICES}
        self.assertEqual(self.lean["tag44"], [(i, sizes.get(i, 0)) for i in range(256)])
        self.assertEqual(self.lean["recovered44"], [
            (t, LABEL44+bytes([t])+pattern(sizes[t])) for t in (1, 2, 6, 8, 10)
        ])

    def test_mask_words44(self):
        self.assertEqual(self.lean["mask44"], self.c44["mask44"])
        self.assertEqual([(t, len(data), data[0]) for t, data in self.lean["mask44"]],
                         [(tag(k), size, ok) for k in RADICES for size, ok in ((3073, 1), (1, 0))])

    def test_fixed_scans65(self):
        self.assertEqual(self.lean["mask65"], self.c["mask65"])
        self.assertEqual([(t, len(data), data[0]) for t, data in self.lean["mask65"]],
                         [(tag(k), size, ok) for k in RADICES for size, ok in ((3841, 1), (1, 0))])
        self.assertEqual(self.lean["ball65"], self.c["ball65"])
        self.assertEqual([data[0] for _, data in self.lean["ball65"]], [1, 0, 1, 1])
        for _, data in self.lean["ball65"]:
            if data[0]:
                self.assertEqual(len(data), 257)
                self.assertEqual(sum(x != 0 for x in data[1:]), 49)

    def test_challenge_expansion44(self):
        self.assertEqual(self.lean["ball44"], self.c44["ball44"])
        self.assertEqual([data[0] for _, data in self.lean["ball44"]], [1, 0, 1, 1])
        for _, data in self.lean["ball44"]:
            if data[0]:
                self.assertEqual(sum(x != 0 for x in data[1:]), 39)

    def test_packed_fields44(self):
        public = bits([(73*i+19) % 1024 for i in range(1024)], 10)
        high = bits([(5*i+3) % 44 for i in range(1024)], 6)
        self.assertEqual(self.lean["key44"], [(256, pattern(32)+public)])
        self.assertEqual(self.lean["challenge44"], [(256, pattern(64)+high)])
        self.assertEqual(self.c44["challenge44"], self.lean["challenge44"])

    def test_frame44(self):
        messages = [(256, pattern(64)+bytes(2)+LABEL44+bytes([tag(k)])
                     + pattern(payload_size(k, DSA44))) for k in RADICES]
        self.assertEqual(self.c44["tag44"], self.lean["tag44"])
        self.assertEqual(self.lean["message44"], messages)
        self.assertEqual(self.c44["message44"], messages)

    def test_primitive_and_suffix(self):
        self.assertEqual(set(self.lean), {"root", "matrix", "short", "ball", "key",
                                          "challenge", "message", "signature", "tag", "recovered",
                                          "tag44", "recovered44", "mask44", "ball44", "mask65", "ball65",
                                          "signature44", "key44", "challenge44", "message44"})
        self.assertEqual(self.lean["root"], [(256, pattern(32)+bytes([6, 5]))])
        self.assertEqual(self.lean["matrix"], [(128, pattern(32)+bytes([j, i]))
                                               for i in range(6) for j in range(5)])
        self.assertEqual(self.lean["short"], [(256, pattern(64)+bytes([j, 0]))
                                              for j in range(11)])
        self.assertEqual(self.lean["ball"], [(256, pattern(48))])

    def test_packed_fields(self):
        public = bits([(73*i+19) % 1024 for i in range(1536)], 10)
        high = bits([(5*i+3) % 16 for i in range(1536)], 4)
        self.assertEqual(self.lean["key"], [(256, pattern(32)+public)])
        self.assertEqual(self.lean["challenge"], [(256, pattern(64)+high)])

    def test_verified_signatures(self):
        self.assertEqual(self.lean["recovered"], [
            (tag(k), LABEL+bytes([tag(k)])+pattern(capacity(k))) for k in (2, 4, 6, 16)
        ])

    def test_all_tag_values(self):
        sizes = {tag(k): capacity(k) for k in RADICES}
        expected = [(i, sizes.get(i, 0)) for i in range(256)]
        self.assertEqual(self.lean["tag"], expected)
        self.assertEqual(self.c["tag"], expected)

    def test_message_bytes(self):
        expected = [(256, pattern(64)+bytes(2)+LABEL+bytes([tag(k)])+pattern(capacity(k)))
                    for k in RADICES]
        self.assertEqual(self.lean["message"], expected)
        self.assertEqual(self.c["message"], expected)

    def test_signature_and_recovery(self):
        self.check_boundaries("signature", self.c, DSA65, 29)

    def test_signature_and_recovery44(self):
        self.check_boundaries("signature44", self.c44, DSA44, 13)

    def check_boundaries(self, kind, c, layout, step):
        self.assertEqual(self.lean[kind], c[kind])
        self.assertEqual([t for t, _ in self.lean[kind]], [tag(k) for k in RADICES])
        # Alternating lower and upper edges of every selected interval,
        # plus a synthetic hint pattern. No signatures are issued.
        count = 256*layout.k
        hints = list(range(0, count, step))
        suffix = (bytes(i % 256 for i in hints).ljust(layout.omega, bytes(1))
                  + bytes(sum(i < end for i in hints) for end in range(256, count+1, 256)))
        for (_, packet), k in zip(self.lean[kind], RADICES, strict=True):
            v = int.from_bytes(pattern(payload_size(k, layout)), "little")
            span = layout.limit//(k//2)
            fields = []
            for i in range(layout.l*256):
                v, d = divmod(v, k)
                u = d-k//2
                z = u*span + (u >= 0) + (i % 2)*(span-1)
                fields.append((1 << (layout.bits-1))-z)
            self.assertEqual(v, 0)
            self.assertEqual(len(packet), layout.seed+layout.suffix)
            self.assertEqual(packet, pattern(layout.seed)+bits(fields, layout.bits)+suffix)


if __name__ == "__main__":
    unittest.main()
