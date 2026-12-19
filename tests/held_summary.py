"""Check the new per-request rows and count successes by cumulative cap."""
import argparse
import csv
from pathlib import Path
import sys

PLANS = {
    44: [(1,128), (2,256), (6,330), (8,384), (10,413), (10,425), (12,458), (14,487)],
    65: [(1,160), (2,320), (6,413), (8,480), (10,531), (12,573), (14,609), (16,640)],
}
CAPS = 1, 32, 512, 4096, 131072
HEADER = "mode,session,request,tag,application_bytes,pattern,first_success_cap".split(",")


def verify(paths, count):
    if count < 1:
        raise ValueError("Positive session count required")
    seen = {}
    for path in paths:
        with path.open(newline="") as src:
            rows = csv.reader(src)
            if next(rows, None) != HEADER:
                raise ValueError("Wrong header")
            for row in rows:
                mode, session, job, tag, size = map(int, row[:5])
                pattern, cap = row[5:]
                cap = int(cap)
                if mode not in PLANS or not (0 <= job < 64 and 0 <= session < count):
                    raise ValueError("Unknown job")
                expected = "repeated" if job%8 < 4 else "varied"
                if (tag, size) != PLANS[mode][job//8] or pattern != expected:
                    raise ValueError("Wrong plan")
                key = mode, session, job
                if cap not in (0, *CAPS) or key in seen:
                    raise ValueError("Invalid outcome or duplicate row")
                seen[key] = cap
    if len(seen) != len(PLANS)*count*64:
        raise ValueError("Incomplete run")
    return seen


def summary(paths, count):
    seen = verify(paths, count)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["mode", "sessions", "requests", *(f"by_{k}" for k in CAPS), "exhausted"])
    for mode in PLANS:
        group = [value for key, value in seen.items() if key[0] == mode]
        out.writerow([mode, count, len(group),
                      *(sum(0 < v <= k for v in group) for k in CAPS), group.count(0)])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("sessions", type=int)
    p.add_argument("paths", type=Path, nargs="+")
    args = p.parse_args()
    summary(args.paths, args.sessions)
