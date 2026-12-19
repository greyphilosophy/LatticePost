"""Compare recovery buffer events in C and Lean on public synthetic data.

The usual recovery harness checks status, output and provider order. This
additional run checks the full ordered memory log, including repeated reads
of shared bytes, right up to a return, rejection or cleanup.
"""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from recovery_path import DSA44, DSA65, HERE, REF, cases
from source_refinement import TARGET, generate


def instrument():
    source = (REF / "latticepost.c").read_text()
    table = source.index("size_t lp_bytes(")
    field = source.index("static uint32_t field(")
    decode = source.index("static int decode(")
    frame = source.index("static void frame(")
    recover = source.index("int lp_recover(")
    end = source.index("static int xof(")

    def replace(body, changes):
        for old, new in changes.items():
            if body.count(old) != 1:
                raise ValueError(f"Review memory observation {old}")
            body = body.replace(old, new)
        return body

    sizes = replace(source[table:field], {
        "return bytes[k == 512 ? 33 : k/2];": "return note_size(bytes, k == 512 ? 33 : k/2);",
    })
    reader = replace(source[field:decode], {
        f"p[{j}]": f"note_load(SIG, p+{j})" for j in range(3)
    })
    loop = replace(source[decode:frame], {
        "memset(msg,": "note_fill(LOCAL, msg,",
        "k*msg[j]": "k*note_load(LOCAL, msg+j)",
        "msg[j] = (uint8_t)carry;": "note_store(msg+j, (uint8_t)carry);",
    })
    wrapper = replace(source[recover:end], {
        "memset(msg,": "note_fill(DEST, msg,",
        "memcpy(input,": "note_copy(LOCAL, LABEL, input,",
        "input[sizeof label] = tag;": "note_store(input + sizeof label, tag);",
        "EVP_PKEY_new_raw_public_key_ex(": "note_key(",
        "EVP_DigestVerify(": "note_verify(",
        "memcpy(msg,": "note_copy(DEST, LOCAL, msg,",
        "OPENSSL_cleanse(": "note_cleanse(",
    })
    return (source[:table] + '#include "refine_events.h"\n' + sizes + reader + loop +
            source[frame:recover] + wrapper + source[end:])


def compare(d, root):
    # Full walks at both extremes. Include all argument, decoding and
    # provider failure paths from the existing recovery comparison.
    fixtures = [(name, data, want) for name, data, want in cases(d)
                if not name.startswith("profile-") or name in ("profile-2", "profile-512")]
    paths = []
    for name, data, _ in fixtures:
        path = root / f"{d.level}-{name}"
        path.write_bytes(data)
        paths.append(path)
    binary = root / "runner"
    (root / "latticepost.c").write_text(instrument())
    cc = [os.environ.get("CC", "cc"), "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror",
          f"-DLP_ML_DSA={d.level}", "-DRECORD_MEMORY", "-I", root, "-I", HERE,
          "-I", REF, HERE / "recovery_path.c", "-lcrypto", "-o", binary]
    if os.environ.get("LP_SANITIZE") == "1":
        cc[1:1] = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all",
                   "-fno-omit-frame-pointer", "-no-pie"]
    subprocess.run(cc, check=True)
    subprocess.run(["lean", "-s", "131072", "-DwarningAsError=true",
                    "--run", HERE / "RefineCases.lean", *paths], check=True)
    for path, (name, data, want) in zip(paths, fixtures, strict=True):
        result = subprocess.run([binary, path], cwd=root, text=True,
                                stdout=subprocess.PIPE, check=True)
        if result.stdout != want + "\n":
            raise AssertionError(f"{path.name} observed recovery changed")
        actual = (root / "events.bin").read_bytes()
        model = Path(str(path) + ".lean.bin").read_bytes()
        if actual != model:
            pos = next((j for j, (x, y) in enumerate(zip(actual, model)) if x != y),
                       min(len(actual), len(model)))
            raise AssertionError(f"{path.name} mismatch at serialized byte {pos}, "
                                 f"C length {len(actual)}, Lean length {len(model)}")
        if name.startswith("profile-"):
            # Six-byte records, three extra bytes for each copy source.
            # Every field here needs all three loads. Each pass updates
            # every byte in order, even when the stored value is zero.
            n = int.from_bytes(data[9:11], "little")
            pk = int.from_bytes(data[7:9], "little")
            frame = (39 if d.level == 44 else 37) + n
            events = 11 + 256 * d.l * (3 + 2*n)
            if len(model) != 6*events + 6 + pk + len(data)-11 + frame:
                raise AssertionError(f"{path.name} incomplete successful trace")
    print(f"Mode {d.level} matched {len(paths)} full recovery memory traces.", flush=True)


class RecoveryMemory(unittest.TestCase):
    def test_memory(self):
        self.assertEqual(generate("clang"), TARGET.read_text())
        for d in DSA44, DSA65:
            with self.subTest(mode=d.level), TemporaryDirectory() as tmp:
                compare(d, Path(tmp))


if __name__ == "__main__":
    unittest.main()
