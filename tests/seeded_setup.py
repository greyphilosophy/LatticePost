"""Exact, synthetic checks for the seeded ideal-function comparison."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main


def put(table, i, value):
    return table[:i] + (value,) + table[i+1:]


def exchange(words, digits, q, radix, reverse=False):
    """Preserve rejected draws, unused words and any ignored high bits."""
    out, recovered = list(words), list(digits)
    j = 0
    for i, word in enumerate(words):
        if j == len(digits):
            break
        high, low = divmod(word, radix)
        if low >= q:
            continue
        out[i] = high*radix + (q-1-digits[j] if reverse else digits[j])
        recovered[j] = q-1-low if reverse else low
        j += 1
    return tuple(out), tuple(recovered)


def energy(u):
    return sum(x*x for x in u)


def reserve(k, j, u, changed):
    rows = [[a-b for a, b in zip(u, v, strict=True)] for v in changed]
    if j == 0:
        assert not any(map(any, rows))
        return 4*k*k*energy(u)
    single = sum(map(energy, rows))/j
    joint = energy(map(sum, zip(*rows, strict=True)))/(2*j*j)
    return joint + (k-j)*single + 2*(k*k+(k-j)**2)*energy(u)


def mix(u):
    """Four-way Walsh gates, repeated on disjoint groups of coordinates."""
    out = []
    for i in range(0, len(u), 4):
        a, b, c, d = u[i:i+4]
        out.extend(((a+b+c+d)/2, (a-b+c-d)/2, (a+b-c-d)/2, (a-b-c+d)/2))
    return out


class SeededSetup(TestCase):
    def test_joint_law_including_tables(self):
        bits = range(2)
        tables = list(product(bits, repeat=2))
        triples = list(product(bits, repeat=3))
        direct, planted = Counter(), Counter()
        for r, s, mat, xi in product(product(triples, repeat=2), tables, tables, bits):
            rho, short, _ = r[xi]
            direct[xi, r, s, mat, rho, mat[rho], s[short]] += 1
            for key, a, x in product(triples, bits, bits):
                rho, short, _ = key
                planted[xi, put(r, xi, key), put(s, short, x), put(mat, rho, a), rho, a, x] += 1
        self.assertEqual(direct.total(), 2048)
        self.assertEqual(planted.total(), 65536)
        self.assertEqual(Counter({k: 32*v for k, v in direct.items()}), planted)

    def test_root_must_go_first(self):
        # The root reply carries the short input. Keeping this reply while
        # treating that input as independent would give the wrong joint law.
        rows = [(s, (rho, s, aux)) for rho, s, aux in product(range(2), repeat=3)]
        independent = list(product(range(2), product(range(2), repeat=3)))
        self.assertEqual(sum(s == reply[1] for s, reply in rows), len(rows))
        self.assertEqual(sum(s == reply[1] for s, reply in independent), len(independent)//2)

    def test_complete_conditional_prefix_law(self):
        for size, q, radix, reverse in [(8, 3, 4, False), (4, 3, 4, True)]:
            direct, patched = Counter(), Counter()
            for words in product(range(size), repeat=3):
                accepted = [z % radix for z in words if z % radix < q]
                if reverse:
                    accepted = [q-1-a for a in accepted]
                for digits in product(range(q), repeat=2):
                    stream, previous = exchange(words, digits, q, radix, reverse)
                    self.assertEqual(exchange(stream, previous, q, radix, reverse), (words, digits))
                    direct[words, tuple(accepted[:2])+digits[len(accepted):]] += 1
                    patched[stream, digits] += 1
            self.assertEqual(direct, patched)

    def test_real_boundaries_and_exhaustion(self):
        q, high = 8380417, 2**23
        self.assertEqual(exchange((q, high, q-1, 0), (1, 2), q, high),
                         ((q, high+1, 2, 0), (0, q-1)))
        self.assertEqual(exchange((9, 15, 8, 0, 4), (1, 2), 9, 16, True),
                         ((9, 15, 7, 6, 4), (0, 8)))
        self.assertEqual(exchange((15, 1), (0, 3), 9, 16, True), ((15, 8), (7, 3)))
        self.assertEqual(exchange((q,)*341, (1,)*256, q, high), ((q,)*341, (1,)*256))

    def test_measured_hidden_reads(self):
        # Two registers per address. Each changed call permutes only its own block.
        k, count = 2, 32
        u = [F(1, 4) if i % 4 == 0 else F(0) for i in range(2*count)]

        def swap(v, address):
            i = 2*address
            return v[:i] + [v[i+1], v[i]] + v[i+2:]

        def branch(v, arm):
            return [x if (i // 4) % 4 == arm else F(0) for i, x in enumerate(mix(v))]

        def miss(v):
            return energy(mix(v)[::2])

        before = reserve(k, 0, u, [u]*count)
        alts = [swap(u, x) for x in range(count)]
        after = reserve(k, 1, u, alts)
        self.assertEqual(before, 4*k*k)
        self.assertLessEqual(after, before)
        split, gap = F(0), F(0)
        for arm in range(4):
            v = branch(u, arm)
            paths = [branch(w, arm) for w in alts]
            available = reserve(k, 1, v, paths)
            split += available
            used = 1
            if arm in (1, 3):
                paths = [swap(w, (x+arm) % count) for x, w in enumerate(paths)]
                used += 1
            remaining = reserve(k, used, v, paths)
            self.assertLessEqual(remaining, available)
            diff = sum(miss(v)-miss(w) for w in paths)
            self.assertLessEqual(diff, remaining)
            gap += diff
        self.assertEqual(split, after)
        self.assertEqual(gap/count, F(1, 32))
        self.assertLessEqual(gap/count, F(4*k*k, count))

    def test_numerical_caps(self):
        def cost(k):
            return F(1, 2**918) + 4*k*k*(F(1, 2**256)+F(1, 2**512))
        self.assertLess(cost(2**60), F(1, 2**133))
        self.assertGreater(cost(2**60), F(1, 2**134))
        self.assertGreater(cost(2**64), F(1, 2**128))
        self.assertLess(cost(2**125), F(1, 8))


if __name__ == "__main__":
    main()
