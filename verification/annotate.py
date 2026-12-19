"""Prepare pinned C copies, proof comments and typed external bindings."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "tests"))
from defensive_invariants import PINS


def attach(source, sidecar):
    # @N is the one-based line BEFORE which to insert one ACSL comment.
    lines = source.splitlines(keepends=True)
    blocks = {}
    for part in re.split(r"(?m)^@", sidecar):
        if not part.strip():
            continue
        n, body = part.strip().split("\n", 1)
        i = int(n) - 1
        if not 0 <= i < len(lines) or any(s in body for s in ("/*", "*/", "#", "??", "\\\n")):
            raise ValueError(f"Bad proof annotation at {n}")
        blocks.setdefault(i, []).append("/*@ " + body + "\n*/\n")
    directives = {}
    if lines[34].strip() == "} work;":
        directives[35] = '#include "memory_model.h"\n'
        for line, name in [(321, "clear_words"), (343, "clear_poly")]:
            if not lines[line-1].strip().startswith("memset("):
                raise ValueError("Expected complete-object memset")
            for i, callee in ((line-1, name), (line, "clear_bytes")):
                directives[i] = "#undef memset\n#define memset " + callee + "\n"
        for line, orig, spec in [
                (278, "OPENSSL_cleanse", "wipe_poly"),
                (283, "OPENSSL_clear_free", "retire_signer"),
                (290, "OPENSSL_zalloc", "(n) new_signer((n),pk)"),
                (291, "OPENSSL_malloc", "(n) new_raw((n),key,pk)"),
                (299, "OPENSSL_clear_free", "retire_raw"),
                (412, "OPENSSL_zalloc", "(n) new_work((n),key,msg,len,sig)"),
                (443, "OPENSSL_cleanse", "wipe_trial"),
                (447, "OPENSSL_clear_free", "retire_work")]:
            if orig+"(" not in lines[line-1]:
                raise ValueError(f"Missing {orig} at {line}")
            sep = "" if spec.startswith("(") else " "
            directives[line-1] = directives.get(line-1, "") + f"#define {orig}{sep}{spec}\n"
            directives[line] = f"#undef {orig}\n"
    annotated = "".join(directives.get(i, "") + "".join(blocks.get(i, ())) + line
                        for i, line in enumerate(lines))
    stripped = re.sub(r"/\*@ .*?\n\*/\n", "", annotated, flags=re.S)
    for directive in directives.values():
        stripped = stripped.replace(directive, "", 1)
    if stripped != source:
        raise ValueError("Proof overlay changed the C program")
    return annotated


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
    shutil.copytree(HERE / "include", out / "include")
    for name, pin in PINS.items():
        raw = (ROOT / "reference" / name).read_bytes()
        if sha256(raw).hexdigest() != pin:
            raise ValueError(f"Review {name} and its contracts before updating its pin")
        side = HERE / (name + ".acsl")
        code = raw.decode("utf-8")
        if side.exists():
            code = attach(code, side.read_text(encoding="utf-8"))
        (out / name).write_text(code, encoding="utf-8")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
