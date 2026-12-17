"""Cross-check deterministic test-only attempts without the signer's NTT.

The C fixture uses the public seed bytes 0..31. No private-key inputs or
signatures are read here. Only checksums of this fixed experiment cross
the process boundary. Use with the binary built by reference/check.sh.
"""
from hashlib import sha256, shake_128, shake_256
from itertools import chain
from struct import pack, unpack
import subprocess
import sys

from fixed_checks import reference, decompose, DSA44, DSA65
from wide_profiles import RADICES, tag

Q = 8380417
N = 256
LABEL = b"Test only / ML-DSA-65 recovery / v1\0"
LABEL44 = b"Test only / ML-DSA-44 recovery / v1.0\0"


def capacity(k, layout):
    return ((k**(256*layout.l)).bit_length()-1)//8


def shake(data, length):
    return shake_256(data).digest(length)


def centered(x):
    return (x + Q//2) % Q - Q//2


def integer(poly):
    # Evaluate at 2^64. A sum of five products has coefficients bounded
    # by 5 * 256 * (q-1)^2 < 2^57, so the coefficients cannot carry.
    return int.from_bytes(pack("<256Q", *(x % Q for x in poly)), "little")


def folded(product):
    terms = unpack("<512Q", product.to_bytes(4096, "little"))
    return [(terms[j] - terms[N+j]) % Q for j in range(N)]


def matmul(matrix, vec):
    blocks = [integer(vec[i:i+N]) for i in range(0, len(vec), N)]
    return [x for row in matrix for x in folded(sum(a*b for a, b in zip(row, blocks, strict=True)))]


def matrix(rho, layout):
    # Direct interpolation from values at the odd powers of zeta.
    # Unlike the signer this uses no butterfly implementation.
    roots = [pow(1753, -(2*int(f"{i:08b}"[::-1], 2)+1), Q) for i in range(N)]
    table = [[pow(r, j, Q) * pow(N, -1, Q) % Q for r in roots] for j in range(N)]

    def entry(row, col):
        data = shake_128(rho + bytes([col, row])).digest(1024)
        vals = [int.from_bytes(data[i:i+3], "little") & 0x7fffff for i in range(0, 1023, 3)]
        vals = [x for x in vals if x < Q][:N]
        assert len(vals) == N
        return integer([sum(a*b for a, b in zip(vals, coeff)) % Q for coeff in table])

    return [[entry(row, col) for col in range(layout.l)] for row in range(layout.k)]


def bits(values, size):
    return sum(v << (size*i) for i, v in enumerate(values)).to_bytes(len(values)*size//8, "little")


def fixture(layout=DSA65):
    expanded = shake(bytes(range(32)) + bytes([layout.k, layout.l]), 128)
    rho, stream = expanded[:32], expanded[32:96]
    a = matrix(rho, layout)
    s = []
    for i in range(layout.l+layout.k):
        data = shake(stream + bytes([i, 0]), 500)
        ns = [x for b in data for x in (b % 16, b//16) if x < (15 if layout == DSA44 else 9)]
        assert len(ns) >= N
        s.extend((2-x%5 if layout == DSA44 else 4-x) for x in ns[:N])
    t = [(x+y) % Q for x, y in zip(matmul(a, s[:layout.l*N]), s[layout.l*N:], strict=True)]
    t1 = [(x+4095)//8192 for x in t]
    t0 = [x-8192*y for x, y in zip(t, t1)]
    secrets = s + t0
    return a, rho + bits(t1, 10), [integer(secrets[i:i+N]) for i in range(0, len(secrets), N)]


def ballot(seed, layout=DSA65):
    data = shake(seed, 256)
    stream = iter(data[8:])
    signs = int.from_bytes(data[:8], "little")
    c = [0]*N
    for i in range(N-layout.tau, N):
        j = next(stream)
        while j > i:
            j = next(stream)
        c[i] = c[j]
        c[j] = 1 - 2*(signs % 2)
        signs //= 2
    return integer(c)


def check_attempt(key, k, index, layout):
    count = layout.l*N
    end = count+layout.k*N
    label = LABEL44 if layout == DSA44 else LABEL
    a, pk, secrets = key
    msg = bytes((13*i+7) % 256 for i in range(capacity(k, layout)))
    mu = shake(shake(pk, 64) + bytes(2) + label + bytes([tag(k)]) + msg, 64)
    value = int.from_bytes(msg, "little")
    span = layout.limit//(k//2)
    lo = []
    for _ in range(count):
        value, d = divmod(value, k)
        u = d - k//2
        lo.append(u*span + int(u >= 0))
    assert value == 0
    words = unpack(f"<{count+45}I", shake(pack("<BI", tag(k), index), 4*(count+45)))
    s = span + 2*layout.beta
    offsets = [x % s for x in words if x < 2**32//s*s][:count]
    y = [l + off - layout.beta for l, off in zip(lo, offsets, strict=True)]
    w = matmul(a, y)
    preimage = mu + bits([decompose(x, layout.gamma)[0] for x in w], 6 if layout == DSA44 else 4)
    seed = shake(preimage, layout.seed)
    c = ballot(seed, layout)
    products = [centered(x) for p in secrets for x in folded(p*c)]
    z = [x+b for x, b in zip(y, products[:count], strict=True)]
    r = [x-b for x, b in zip(w, products[count:end], strict=True)]
    v = products[end:]
    suffix = reference(z, lo, span, r, v, layout)
    trace = sha256(pk + preimage)
    for word in chain(lo, offsets, z, w, r, v):
        trace.update(pack("<i", word))
    trace.update(seed + (suffix or bytes(layout.suffix)))
    return int(suffix is not None), trace.hexdigest()


def main():
    if len(sys.argv) not in (2, 3) or sys.argv[2:] not in ([], ["44"], ["65"]):
        raise SystemExit("Usage: reference.py BINARY [44|65]")
    layout = DSA44 if sys.argv[2:] == ["44"] else DSA65
    key = fixture(layout)
    data = subprocess.check_output([sys.argv[1], "vectors"], text=True)
    profiles = {tag(k): k for k in RADICES}
    seen, accepted = set(), set()
    for line in data.splitlines():
        t, length, idx, ok, digest = line.split()
        k, idx = profiles[int(t)], int(idx)
        assert int(length) == capacity(k, layout) and (k, idx) not in seen
        seen.add((k, idx))
        expected = check_attempt(key, k, idx, layout)
        assert expected == (int(ok), digest), (k, idx, expected, line)
        if int(ok):
            accepted.add((k, idx))
    # The long fixtures skip directly to a known accepted draw after index 0.
    quick, long = ([(2, 2), (4, 29), (6, 5)], [(8, 290), (10, 1039)]) if layout == DSA44 else (
        [(2, 7), (4, 4), (6, 138)], [(16, 2081)])
    assert seen == {(k, 0) for k in RADICES} | set(long) | {
        (k, i) for k, end in quick for i in range(1, end+1)}
    assert accepted == set(quick+long)
    print(f"{len(seen)} traces match across 33 profiles, including {len(accepted)} verified signatures.")


if __name__ == "__main__":
    main()
