"""Independent checks of the ideal-stream model using only public fixtures."""
from fractions import Fraction
from hashlib import shake_128, shake_256
from math import comb
from unittest import TestCase, main

from reference import LABEL, Q, ballot, integer, shake
from seeded_setup import exchange, mix
from wide_profiles import RADICES, capacity, tag, width


def expand(buf):
    """Sparse representation used in StreamView, with a fatal short prefix."""
    terms = {}
    for j in buf[8:]:
        i = 207 + len(terms)
        if i == 256:
            break
        if j <= i:
            bit, offset = divmod(len(terms), 8)
            if j in terms:
                terms[i] = terms[j]
            terms[j] = 1 - 2*((buf[bit] >> offset) & 1)
    return terms if len(terms) == 49 else None


def mask(words, s):
    cut = (2**32 // s) * s
    accepted = [x % s for x in words if x < cut]
    return accepted[:1280] if len(accepted) >= 1280 else None


class StreamInterface(TestCase):
    def test_full_setup_round_trip(self):
        seed = bytes(range(32)) + bytes([6, 5])
        root = shake(seed, 179)
        self.assertEqual(shake(seed, 128), root[:128])
        roles = set()
        for i in range(41):
            short = i >= 30
            if short:
                addr = root[32:96] + bytes([i-30, 0])
                raw = shake(addr, 537)
                values = tuple(x for b in raw[:500] for x in (b % 16, b//16))
                q, radix = 9, 16
                packed = bytes(a+16*b for a, b in zip(values[::2], values[1::2], strict=True))
                self.assertEqual(packed, raw[:500])
            else:
                addr = root[:32] + bytes([i % 5, i // 5])
                raw = shake_128(addr).digest(1053)
                values = tuple(int.from_bytes(raw[j:j+3], "little") for j in range(0, 1023, 3))
                q, radix = Q, 2**23
                self.assertEqual(b"".join(x.to_bytes(3, "little") for x in values), raw[:1023])
            roles.add((short, addr))
            expected = [x % radix for x in values if x % radix < q][:256]
            if short:
                expected = [8-x for x in expected]
            filler = tuple((i+3*j) % q for j in range(256))
            patch, found = exchange(values, filler, q, radix, short)
            self.assertEqual(tuple(expected), found)
            self.assertEqual(exchange(patch, found, q, radix, short), (values, filler))
            self.assertEqual([x//radix for x in values], [x//radix for x in patch])
            self.assertEqual([x for x in values if x % radix >= q],
                             [x for x in patch if x % radix >= q])
        self.assertEqual(len(roles), 41)

    def test_wire_lengths(self):
        # The root and matrix inputs both have length 34 but use distinct functions.
        domains = {(256, 34), (128, 34), (256, 66), (256, 48), (256, 832), (256, 1952)}
        for k in RADICES:
            frame = LABEL + bytes([tag(k)]) + bytes(capacity(k))
            addr = bytes(64) + bytes(2) + frame
            self.assertNotIn((256, len(addr)), domains)
            domains.add((256, len(addr)))
        self.assertEqual(len(domains), 6+33)

    def test_mixed_query(self):
        # Group amplitudes by address and length. Flip the response bit
        # using the parity of the requested prefix, preserving each address.
        requests = [(role, n) for role in range(8) for n in (0, 1, 47, 48, 129, 1100)]
        gates = [(0,), (1,), tuple(range(2, 8))]
        prefixes = (128, 500, 1023, 48, 256, 64, 64, 0)
        state = mix([Fraction((13*j+3) % 19 - 9, 11) for j in range(2*len(requests))])
        routed, direct = state.copy(), state.copy()
        for group in gates:
            for i, (role, n) in enumerate(requests):
                if role not in group:
                    continue
                f = shake_128 if role == 2 else shake_256
                data = f(bytes([role])).digest(1100)
                prefix = prefixes[role]
                reply = data[:min(prefix, n)] + data[prefix:n]
                self.assertEqual(reply, f(bytes([role])).digest(n))
                if sum(reply) % 2:
                    routed[2*i:2*i+2] = reversed(routed[2*i:2*i+2])
        for i, (role, n) in enumerate(requests):
            f = shake_128 if role == 2 else shake_256
            if sum(f(bytes([role])).digest(n)) % 2:
                direct[2*i:2*i+2] = reversed(direct[2*i:2*i+2])
        self.assertNotEqual(state, direct)
        self.assertEqual(routed, direct)

    def test_ball_and_exhaustion(self):
        for i in range(64):
            seed = shake(bytes([i]), 48)
            data = shake(seed, 350)
            terms = expand(data[:256])
            self.assertEqual(terms, expand(data))
            self.assertEqual(integer([terms.get(i, 0) for i in range(256)]), ballot(seed))
        # 199 rejections followed by exactly 49 successes. Repeated index
        # zero exercises displacement, and an index equal to i is allowed.
        head = bytes([1]) + bytes(7)
        self.assertEqual(len(expand(head + bytes([255])*199 + bytes(49))), 49)
        self.assertEqual(expand(head + bytes(range(207, 256)))[207], -1)
        short = head + bytes([255])*200 + bytes(48)
        self.assertIsNone(expand(short))
        self.assertEqual(len(expand(short + bytes(1))), 49)

    def test_mask_boundary_all_profiles(self):
        for k in RADICES:
            s = width(k)+392
            cut = 2**32 // s * s
            self.assertLess(cut, 2**32)
            self.assertEqual(mask([cut]*45 + [cut-1]*1280, s), [s-1]*1280)
            self.assertIsNone(mask([cut]*46 + [0]*1279, s))
            self.assertEqual(mask([s, cut, 2*s+1] + [0]*1322, s)[:2], [0, 1])

    def test_exact_tails_and_certificates(self):
        def tail(n, k, a, b, bits, r, certified):
            # Successive binomial terms with exact integer division.
            term = comb(n, k)*a**k*(b-a)**(n-k)
            total = term
            for j in range(k, n):
                term, rem = divmod(term*(n-j)*a, (j+1)*(b-a))
                self.assertEqual(rem, 0)
                total += term
            self.assertLess(total*2**bits, b**n)
            self.assertLessEqual((b+a*(r-1))**n * 2**certified, b**n * r**k)

        for k in RADICES:
            tail(1325, 46, 2**32 % (width(k)+392), 2**32, 317, 294, 309)
        self.assertLessEqual((2**32+524483*293)**1325 * 2**309, 2**(32*1325)*294**46)
        tail(341, 86, 2**23-Q, 2**23, 586, 345, 582)
        tail(1000, 745, 7, 16, 285, 4, 280)
        tail(248, 200, 48, 256, 325, 18, 321)
        cost = (30*Fraction(1, 2**582) + 11*Fraction(1, 2**280) + Fraction(1, 2**918)
                + 2**104*(Fraction(1, 2**309)+Fraction(1, 2**321)))
        self.assertLess(cost, Fraction(1, 2**204))


if __name__ == "__main__":
    main()
