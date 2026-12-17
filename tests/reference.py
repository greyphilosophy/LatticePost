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

from fixed_checks import reference, decompose
from wide_profiles import RADICES, tag, capacity, width

Q = 8380417
N = 256
LABEL = b"Test only / ML-DSA-65 recovery / v1\0"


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


def matrix(rho):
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

    return [[entry(row, col) for col in range(5)] for row in range(6)]


def bits(values, size):
    return sum(v << (size*i) for i, v in enumerate(values)).to_bytes(len(values)*size//8, "little")


def fixture():
    expanded = shake(bytes(range(32)) + bytes([6, 5]), 128)
    rho, stream = expanded[:32], expanded[32:96]
    a = matrix(rho)
    s = []
    for i in range(11):
        data = shake(stream + bytes([i, 0]), 500)
        ns = [x for b in data for x in (b % 16, b//16) if x <= 8]
        assert len(ns) >= N
        s.extend(4-x for x in ns[:N])
    t = [(x+y) % Q for x, y in zip(matmul(a, s[:1280]), s[1280:], strict=True)]
    t1 = [(x+4095)//8192 for x in t]
    t0 = [x-8192*y for x, y in zip(t, t1)]
    secrets = s + t0
    return a, rho + bits(t1, 10), [integer(secrets[i:i+N]) for i in range(0, len(secrets), N)]


def ballot(seed):
    data = shake(seed, 256)
    stream = iter(data[8:])
    signs = int.from_bytes(data[:8], "little")
    c = [0]*N
    for i in range(207, N):
        j = next(stream)
        while j > i:
            j = next(stream)
        c[i] = c[j]
        c[j] = 1 - 2*(signs % 2)
        signs //= 2
    return integer(c)


def check_attempt(key, k, index):
    a, pk, secrets = key
    msg = bytes((13*i+7) % 256 for i in range(capacity(k)))
    mu = shake(shake(pk, 64) + bytes(2) + LABEL + bytes([tag(k)]) + msg, 64)
    value = int.from_bytes(msg, "little")
    span = width(k)
    lo = []
    for _ in range(1280):
        value, d = divmod(value, k)
        u = d - k//2
        lo.append(u*span + int(u >= 0))
    assert value == 0
    words = unpack("<1325I", shake(pack("<BI", tag(k), index), 5300))
    s = span + 392
    offsets = [x % s for x in words if x < 2**32//s*s][:1280]
    y = [l + off - 196 for l, off in zip(lo, offsets, strict=True)]
    w = matmul(a, y)
    preimage = mu + bits([decompose(x)[0] for x in w], 4)
    seed = shake(preimage, 48)
    c = ballot(seed)
    products = [centered(x) for p in secrets for x in folded(p*c)]
    z = [x+b for x, b in zip(y, products[:1280], strict=True)]
    r = [x-b for x, b in zip(w, products[1280:2816], strict=True)]
    v = products[2816:]
    suffix = reference(z, lo, span, r, v)
    trace = sha256(pk + preimage)
    for word in chain(lo, offsets, z, w, r, v):
        trace.update(pack("<i", word))
    trace.update(seed + (suffix or bytes(3261)))
    return int(suffix is not None), trace.hexdigest()


def main():
    key = fixture()
    data = subprocess.check_output([sys.argv[1], "vectors"], text=True)
    profiles = {tag(k): k for k in RADICES}
    seen, accepted = set(), set()
    for line in data.splitlines():
        t, length, idx, ok, digest = line.split()
        k, idx = profiles[int(t)], int(idx)
        assert int(length) == capacity(k) and (k, idx) not in seen
        seen.add((k, idx))
        expected = check_attempt(key, k, idx)
        assert expected == (int(ok), digest), (k, idx, expected, line)
        if int(ok):
            accepted.add((k, idx))
    assert seen == {(k, 0) for k in RADICES} | {(16, 2081)} | {
        (k, i) for k, end in [(2, 7), (4, 4), (6, 138)] for i in range(1, end+1)}
    assert accepted == {(2, 7), (4, 4), (6, 138), (16, 2081)}
    print(f"{len(seen)} traces match across 33 profiles, including {len(accepted)} verified signatures.")


if __name__ == "__main__":
    main()
