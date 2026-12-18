"""Attach proof comments to the pinned C inputs in a build directory."""
from hashlib import sha256
from pathlib import Path
import re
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
    annotated = "".join("".join(blocks.get(i, ())) + line for i, line in enumerate(lines))
    if re.sub(r"/\*@ .*?\n\*/\n", "", annotated, flags=re.S) != source:
        raise ValueError("Proof overlay changed the C program")
    return annotated


def prepare(out):
    out.mkdir(parents=True, exist_ok=True)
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
