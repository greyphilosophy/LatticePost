"""Independent integer checks for docs/completion.md. No key generation or timing."""
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, localcontext
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path
import csv
import sys
import unittest

Q = 8380417
B = 8192
POST = {44: Fraction(286, 1000), 65: Fraction(256, 1000)}
PARAMS = {
    44: (4, 4, 2, 39, 95232, 80, 130993),
    65: (5, 6, 4, 49, 261888, 55, 524091),
}


def box(tau, cap, integrated=False, base=B):
    """Count word sums <= cap, or sum of cap+1-sum over that range."""
    dim = tau + int(integrated)
    return sum((-1)**j * comb(tau, j) * comb(cap-base*j+dim, dim)
               for j in range(min(tau, cap//base)+1))


def adjustment(tau, gamma, base=B):
    half = base//2
    mean = (Fraction(tau, 2)
            + Fraction(2*box(tau, (half-1)*tau-1, True, base), base**tau))
    tail = Fraction(2*box(tau, half*tau-gamma, False, base), base**tau)
    return mean, tail


def first_moment_floor(mode, width):
    cols, rows, eta, tau, gamma, omega, _ = PARAMS[mode]
    length = 2*(gamma-eta*tau)-1
    m, rem = divmod(Q, 2*gamma)
    assert rem == 1
    n = 256*rows
    rank_loss = Fraction(256, (2*eta+1)**(2*cols)) + Fraction(256, width**(cols-1))
    cells = Fraction((Q-1)*m*length, Q*Q)**n
    mean, tail = adjustment(tau, gamma)
    return (1-rank_loss)*cells*(1-n*tail-Fraction(n*mean, (omega+1)*length))


def rate(mode, half_radix):
    cols, _, eta, tau, _, _, limit = PARAMS[mode]
    w = limit//half_radix
    return Fraction(w, w+2*eta*tau)**(256*cols)


def floor(mode, half_radix, attempts):
    g = rate(mode, half_radix)
    # Common-gate chord, rational geometric estimate, then the classical
    # simulation error for a job with no external reads.
    loss = Fraction(attempts**2, 2**(2280 if mode == 44 else 2301))
    return POST[mode]*attempts*g/(1+attempts*g) - loss


def geometric_floor(mode, half_radix, n):
    # Round the failure probability UP after every squaring. This keeps
    # the lower bound rigorous without raising a 25,000-bit integer to n.
    if n < 1 or n & (n-1):
        raise ValueError("power-of-two cap required")
    unit = 1 << 1024
    failure = unit - int(unit*rate(mode, half_radix))
    for _ in range(n.bit_length()-1):
        failure = (failure*failure + unit-1)//unit
    correction = 0 if n == 1 else Fraction(n*n, 2**(2280 if mode == 44 else 2301))
    return POST[mode]*Fraction(unit-failure, unit) - correction


def release_ceiling(mode, half_radix, n):
    """Upper bound over the shared ideal lookup table and private bytes."""
    if n < 1 or n & (n-1):
        raise ValueError("power-of-two cap required")
    unit = 1 << 1024
    failure = int(unit*(1-rate(mode, half_radix)))
    for _ in range(n.bit_length()-1):
        failure = failure*failure//unit
    return Fraction(unit-failure, unit)


def exponent(value):
    """Largest e with value <= 2^-e on the binary grid."""
    if not 0 < value <= 1 or value.denominator & (value.denominator-1):
        raise ValueError("expected a positive probability bound")
    return value.denominator.bit_length()-1-(value.numerator-1).bit_length()


def finite_floor(mode, half_radix, n):
    g = rate(mode, half_radix)
    b, e = (415, 2280) if mode == 44 else (308, 2301)
    good = max(0, 1-Fraction(n, 2**b))
    return good*POST[mode]*n*g/(1+n*g) - Fraction(comb(n, 2), 2**e)


def retained_fraction(mode, n):
    # Discard an entire table on a single short entry. Bound the retained
    # mask fraction from below using Bernoulli, including unused slots.
    table_bits, mask_bits = {44: (275, 416), 65: (41, 309)}[mode]
    return (1-Fraction(1, 2**table_bits))*max(0, 1-Fraction(n, 2**mask_bits))


def round_lower(value):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 10, ROUND_FLOOR
        return format(Decimal(value.numerator)/Decimal(value.denominator), "E")


def round_upper(value):
    with localcontext() as ctx:
        ctx.prec, ctx.rounding = 10, ROUND_CEILING
        return format(Decimal(value.numerator)/Decimal(value.denominator), "E")


def profile_table():
    from wide_profiles import RADICES, tag
    for mode, (cols, _, _, _, _, _, limit) in PARAMS.items():
        for radix in RADICES:
            half = radix//2
            size = ((radix**(256*cols)).bit_length()-1)//8
            row = [mode, tag(radix), radix, size, limit//half]
            caps = (1, 512, 131072)
            values = [geometric_floor(mode, half, n) for n in caps]
            row.extend(map(round_lower, values))
            for n, value in zip(caps, values, strict=True):
                row.append(round_lower(retained_fraction(mode, n)*max(0, value)))
            upper = [release_ceiling(mode, half, n) for n in caps]
            row.extend(map(round_upper, upper))
            row.extend(map(exponent, upper))
            yield row


def lean_rows(rows):
    """Render the certificate data. Lean separately checks the rounded bounds."""
    def entry(upper, power):
        decimal = Decimal(upper)
        places = -decimal.as_tuple().exponent
        digits = int(decimal.scaleb(places))
        return f"⟨{digits},{places},{power}⟩"

    lines = ["import GuardEntries", "",
             "/- Generated by python3 tests/completion.py --lean. -/",
             "namespace LatticePost.Completion.Guard", ""]
    for mode in PARAMS:
        lines.append(f"def rows{mode} : List Row := [")
        data = []
        for row in rows:
            if row[0] != mode:
                continue
            cells = ",".join(entry(row[11+j], row[14+j]) for j in range(3))
            data.append(f"  ⟨{row[1]},{row[3]},{cells}⟩")
        lines.append(",\n".join(data) + "]")
        lines.append("")
    lines.append("end LatticePost.Completion.Guard")
    return "\n".join(lines) + "\n"


def lean_floors(rows):
    """Serialize only the displayed digits. Lean derives the lower estimates."""
    def entry(value):
        decimal = Decimal(value)
        places = -decimal.as_tuple().exponent
        digits = int(decimal.scaleb(places))
        return f"⟨{digits},{places}⟩"

    lines = ["import LowerEntries", "",
             "/- Generated by python3 tests/completion.py --lean-floors. -/",
             "namespace LatticePost.Completion.Lower", ""]
    for mode in PARAMS:
        lines.append(f"def rows{mode} : List Row := [")
        data = []
        for row in rows:
            if row[0] != mode:
                continue
            cells = ",".join(f"⟨{entry(row[5+j])},{entry(row[8+j])}⟩" for j in range(3))
            data.append(f"  ⟨{row[1]},{row[3]},{cells}⟩")
        lines.append(",\n".join(data) + "]")
        lines.append("")
    lines.append("end LatticePost.Completion.Lower")
    return "\n".join(lines) + "\n"


class Completion(unittest.TestCase):
    def test_variable_challenges(self):
        # Two keys and two choices of challenge. Keep one key throughout.
        d, gate = 5, 3
        for values in product(range(gate+1), repeat=4):
            probs = [Fraction(x, d) for x in values]
            avg = min(sum(probs[:2]), sum(probs[2:]))/2
            for order in product(range(2), repeat=4):
                actual = sum(1-prod(1-probs[2*c+k] for c in order) for k in range(2))/2
                g = Fraction(gate, d)
                self.assertGreaterEqual(actual, avg/g*(1-(1-g)**len(order)))

    def test_shared_expansion(self):
        # Compare the two views exactly on a noninjective address map.
        # Count fatal exits as failures. Fresh draws may repeat a seed.
        addresses = (0, 0, 1, 2)
        for n in range(1, 5):
            repeat, diff = 0, 0
            for slots in product(range(4), repeat=n):
                repeated = len({addresses[k] for k in slots}) < n
                repeat += int(repeated)
                for seeds in product(range(2), repeat=n):
                    base = {}
                    real = [base.setdefault(addresses[k], s)
                            for k, s in zip(slots, seeds, strict=True)]
                    for table in product((None, 0, 1), repeat=2):
                        def run(inputs):
                            for k, v in zip(slots, inputs, strict=True):
                                if table[v] is None:
                                    return False
                                if table[v] == k % 2:
                                    return True
                            return False
                        if run(seeds) != run(real):
                            diff += 1
                            self.assertTrue(repeated)
            self.assertLessEqual(diff, repeat * 2**n * 9)
            self.assertLessEqual(Fraction(repeat, 4**n), Fraction(comb(n, 2), 2))

    def test_rounded_postcheck_constants(self):
        for mode, keep, cell, final, mean, bad in (
                (44, 216, 429, 92, 11799, 1), (65, 307, 315, 96, 13222, 0)):
            _, rows, eta, tau, gamma, hints, _ = PARAMS[mode]
            length = 2*(gamma-eta*tau)-1
            m = (Q-1)//(2*gamma)
            mass = Fraction((Q-1)*m*length, Q**2)**(256*rows)
            penalty = 256*rows*(Fraction(bad, 10**11)+Fraction(mean, (hints+1)*length))
            self.assertGreater(mass*1000, cell)
            self.assertGreaterEqual((1-penalty)*1000, keep)
            self.assertGreaterEqual(keep*cell, 1000*final)
            self.assertGreaterEqual(999*final, 90_000)

    def test_centered_postcheck(self):
        for mode, low, high, var, cell, keep, final in (
                (44, 11779, 11799, 79359344, 429, 670, 287),
                (65, 13197, 13222, 99867649, 315, 816, 257)):
            _, rows, eta, tau, gamma, hints, _ = PARAMS[mode]
            n = 256*rows
            length = 2*(gamma-eta*tau)-1
            mean, tail = adjustment(tau, gamma)
            self.assertLessEqual(low, mean-Fraction(tau, 2))
            self.assertLessEqual(mean, high)
            square = Fraction(tau*(B**2-1), 12) + Fraction(tau**2, 4)
            self.assertLessEqual(square-low**2, var)
            spread = n*(tau*var + length*high)
            gap = length*(hints+1) - n*high
            self.assertGreater(gap, 0)
            shift = spread//gap
            extreme = Fraction(mode == 44, 10**11)
            self.assertLessEqual(tail, extreme)
            loss = Fraction(spread+shift**2, (gap+shift)**2) + n*extreme
            self.assertGreaterEqual((1-loss)*1000, keep)
            self.assertGreaterEqual(keep*cell, 1000*final)
            self.assertGreaterEqual(Fraction(999*final, 10**6), POST[mode])

    def test_shared_digits_and_centered_hints(self):
        # Three adjacent sums share inputs. Their magnitudes are correlated.
        # Enumerate all the residual digits to check centering and variance.
        def mean(values):
            return Fraction(sum(values), len(values))

        def variance(values):
            return mean([v*v for v in values]) - mean(values)**2

        length = 5
        magnitudes, totals, centered, noises = [], [], [], []
        for x in product(range(-1, 2), repeat=3):
            a = [abs(x[i]+x[i-1]) for i in range(3)]
            counts = [max(0, a[i]-(i % 2)) for i in range(3)]
            magnitudes.append(a)
            totals.append(sum(a))
            trial = []
            for y in product(range(length), repeat=3):
                hints = sum(u < c for u, c in zip(y, counts, strict=True))
                noise = length*hints-sum(counts)
                value = sum(a)+noise
                self.assertGreaterEqual(value, length*hints)
                trial.append(noise)
                centered.append(value)
            self.assertEqual(mean(trial), 0)
            self.assertEqual(variance(trial), sum(c*(length-c) for c in counts))
            noises.append(variance(trial))
        separate = sum(variance(v) for v in zip(*magnitudes, strict=True))
        self.assertGreater(variance(totals), separate)
        self.assertLessEqual(variance(totals), 2*separate)
        self.assertEqual(mean(centered), mean(totals))
        self.assertEqual(variance(centered), variance(totals)+mean(noises))
        self.assertLessEqual(variance(centered), 2*separate+length*mean(totals))

    def test_full_table_and_padded_words(self):
        self.assertEqual(Fraction(2**256, 2**433), Fraction(1, 2**177))
        # Under a full table each usable draw has one of two offsets.
        # A fatal draw after the first release must be ignored.
        for outcomes in product((False, True), repeat=2):
            for n in range(5):
                ideal = sum(any(outcomes[x] for x in xs)
                            for xs in product(range(2), repeat=n))
                finite = 0
                for xs in product((0, 0, 1, 1, None), repeat=n):
                    for x in xs:
                        if x is None:
                            break
                        if outcomes[x]:
                            finite += 1
                            break
                self.assertGreaterEqual(finite*2**n, ideal*4**n)

    def test_shared_table_chord(self):
        # Check the rational lower bound in a small experiment where a
        # shared challenge table can make success impossible on some keys.
        for n in range(1, 6):
            for mask_count in (2, 4, 8, 512):
                g = Fraction(1, 2)
                eligible = mask_count//2
                # Group tables by the number of successful eligible inputs.
                actual = sum(comb(eligible, s)*(1-(1-Fraction(s, mask_count))**n)
                             for s in range(eligible+1)) / 2**eligible
                if mask_count <= 8:
                    direct = Fraction()
                    for bits in product(range(2), repeat=mask_count):
                        p = Fraction(sum(bits[:eligible]), mask_count)
                        direct += (1-(1-p)**n)/2**mask_count
                    self.assertEqual(actual, direct)
                if n == 1:
                    self.assertEqual(actual, Fraction(1, 4))
                bound = Fraction(1, 2)*n*g/(1+n*g) - Fraction(n*n, mask_count)
                if mask_count == 512:
                    self.assertGreater(bound, 0)
                self.assertGreaterEqual(actual, bound)

    def test_conservative_44(self):
        self.assertEqual(Fraction(2**256, 2**433), Fraction(1, 2**177))
        for n in (1, 2, 512, 131072, 2**128):
            # Bernoulli permits a fast lower bound on the retained fraction.
            mask = 1-Fraction(n, 2**416)
            expansion = 1-Fraction(1, 2**177)
            self.assertGreater(mask*expansion, 1-Fraction(1, 2**176))
            for k in (*range(1, 33), 256):
                g = rate(44, k)
                lower = POST[44]*g if n == 1 else floor(44, k, n)
                self.assertGreater(mask*expansion*lower, 0)
                if n != 1:
                    self.assertLessEqual(mask*expansion*lower, finite_floor(44, k, n))

    def test_finite_tails(self):
        for mode, mask, ball, exp in ((44, 416, 433, 415), (65, 309, 321, 308)):
            self.assertLess(Fraction(1, 2**mask)+Fraction(1, 2**ball), Fraction(1, 2**exp))
            for k in (*range(1, 33), 256):
                for n in (1, 512, 131072, 2**104, 2**128):
                    self.assertGreater(finite_floor(mode, k, n), 0)

    def test_count_negative_and_exact_edges(self):
        for base in (2, 4, 6):
            for tau in (1, 2, 3, 4):
                sums = [sum(xs) for xs in product(range(base), repeat=tau)]
                for bound in range(-1, tau*base+1):
                    self.assertEqual(box(tau, bound, False, base), sum(s <= bound for s in sums))
                    self.assertEqual(box(tau, bound, True, base),
                                     sum(max(0, bound+1-s) for s in sums))

    def test_every_sign_pattern_small(self):
        for tau in range(1, 5):
            words = list(product(range(-1, 3), repeat=tau))
            for signs in product((-1, 1), repeat=tau):
                vals = [abs(sum(a*b for a, b in zip(x, signs))) for x in words]
                for gamma in range(1, 2*tau+2):
                    mean, tail = adjustment(tau, gamma, 4)
                    self.assertLessEqual(Fraction(sum(vals), len(words)), mean)
                    self.assertLessEqual(Fraction(sum(v >= gamma for v in vals), len(words)), tail)

    def test_cyclic_cell_endpoints(self):
        # Complete toy cycles, including the cell containing the exceptional residue.
        for m, gamma, beta in ((4, 6, 1), (5, 8, 3), (16, 7, 2), (44, 5, 1)):
            q = 2*gamma*m + 1

            def high(r):
                return ((r % q + gamma-1)//(2*gamma)) % m

            def low(r):
                v = r - high(r)*2*gamma
                return v-q if v > q//2 else v

            for j in range(m):
                good = [r for r in range(q) if high(r) == j and abs(low(r)) < gamma-beta]
                self.assertEqual(len(good), 2*(gamma-beta)-1)
                for v in range(1-gamma, gamma):
                    self.assertLessEqual(sum(high(r+v) != j for r in good), abs(v))

    def test_gate_mixture(self):
        for total in range(1, 8):
            for gate in range(1, total+1):
                for s in range(gate+1):
                    for n in range(1, 8):
                        p, g = Fraction(s, total), Fraction(gate, total)
                        self.assertGreaterEqual(1-(1-p)**n, p/g*(1-(1-g)**n))
                        self.assertGreaterEqual(1-(1-g)**n, n*g/(1+n*g))
        # Taking a power after first averaging over keys can overpromise.
        self.assertGreater(1-(1-Fraction(1, 2))**2, Fraction(1, 2))

    def test_profiles(self):
        for mode, (_, _, eta, tau, gamma, _, limit) in PARAMS.items():
            self.assertEqual(Q, 1023*B+1)
            self.assertLess(2*(2*eta)**2, Q)
            mean, tail = adjustment(tau, gamma)
            self.assertLess(mean, 11799 if mode == 44 else 13222)
            self.assertLess(tail, Fraction(1, 10**11))
            for k in (*range(1, 33), 256):
                self.assertGreater(first_moment_floor(mode, limit//k), Fraction(9, 100))
                self.assertGreater(floor(mode, k, 2**104), 0)

    def test_geometric_floor(self):
        for mode, half, by512 in ((44, 3, 28599), (44, 5, 19754),
                                  (65, 3, 25599), (65, 8, 5605)):
            g = rate(mode, half)
            e = 2280 if mode == 44 else 2301
            for n in (1, 2, 4, 8):
                exact = POST[mode]*(1-(1-g)**n)
                if n > 1:
                    exact -= Fraction(n*n, 2**e)
                self.assertLessEqual(geometric_floor(mode, half, n), exact)
            for n, minimum in ((512, by512), (131072, 28599 if mode == 44 else 25599)):
                value = geometric_floor(mode, half, n)
                self.assertGreater(value, floor(mode, half, n))
                value *= retained_fraction(mode, n)
                self.assertGreater(value, Fraction(minimum, 10**5))

    def test_profile_table(self):
        rows = list(profile_table())
        self.assertEqual(len(rows), 66)
        source = Path(__file__).resolve().parents[1] / "proofs" / "GuardNumbers.lean"
        self.assertEqual(lean_rows(rows), source.read_text(encoding="utf-8"))
        floors = source.with_name("LowerNumbers.lean")
        self.assertEqual(lean_floors(rows), floors.read_text(encoding="utf-8"))
        self.assertEqual(len({(r[0], r[1]) for r in rows}), 66)
        for mode, _, radix, size, _, *bounds in rows:
            half = radix//2
            self.assertLessEqual(256**size, radix**(256*PARAMS[mode][0]))
            self.assertLess(radix**(256*PARAMS[mode][0]), 256**(size+1))
            for j, n in enumerate((1, 512, 131072)):
                lower = geometric_floor(mode, half, n)
                self.assertTrue(0 < Fraction(bounds[j]) <= lower)
                kept = retained_fraction(mode, n)
                self.assertTrue(0 < Fraction(bounds[j+3]) <= kept*lower)

                ceiling = release_ceiling(mode, half, n)
                self.assertTrue(lower <= ceiling <= Fraction(bounds[j+6]) <= 1)
                e = bounds[j+9]
                self.assertTrue(Fraction(1, 2**(e+1)) < ceiling <= Fraction(1, 2**e))

    def test_documented_intervals(self):
        guide = Path(__file__).resolve().parents[1] / "docs" / "completion.md"
        text = guide.read_text(encoding="utf-8")
        examples = {(44, 10), (65, 16)}
        for mode, tag, _, size, _, *bounds in profile_table():
            if (mode, tag) in examples:
                # Use exact rational arithmetic on the kernel-checked decimals.
                low = int(100000*Fraction(bounds[4]))
                high = -(-100000*Fraction(bounds[7]) // 1)
                self.assertIn(f"| {mode} | {tag} | {size} bytes | "
                              f"{low//1000}.{low%1000:03d}% | "
                              f"{high//1000}.{high%1000:03d}% |", text)
                examples.remove((mode, tag))
        self.assertFalse(examples)

    def test_upper_rounding(self):
        for mode in PARAMS:
            for half in (1, 3, 5, 8, 32, 256):
                g = rate(mode, half)
                for n in (1, 2, 4, 8):
                    exact = 1-(1-g)**n
                    upper = release_ceiling(mode, half, n)
                    self.assertLessEqual(exact, upper)
                    self.assertLess(upper-exact, Fraction(2*n, 2**1024))
                for cap in (0, 3):
                    with self.assertRaises(ValueError):
                        release_ceiling(mode, half, cap)

    def test_retained_fraction(self):
        for mode, seed_bytes, entry, mask in ((44, 32, 531, 416), (65, 48, 425, 309)):
            table = 1-Fraction(256**seed_bytes, 2**entry)
            for n in (0, 1, 2, 8, 128):
                exact = table*(1-Fraction(1, 2**mask))**n
                self.assertLessEqual(retained_fraction(mode, n), exact)
                self.assertEqual(retained_fraction(mode, n), table*(1-Fraction(n, 2**mask)))
            self.assertEqual(retained_fraction(mode, 2**mask+1), 0)

    def test_table(self):
        for mode, half, first, by512, extended in (
                (44, 3, 7418, 26597, 28591), (44, 5, 654, 15433, 28505),
                (65, 3, 14530, 24748, 25596), (65, 8, 123, 5072, 25201)):
            self.assertGreater(POST[mode]*rate(mode, half), Fraction(first, 10**6))
            self.assertGreater(floor(mode, half, 512), Fraction(by512, 10**5))
            self.assertGreater(floor(mode, half, 131072), Fraction(extended, 10**5))


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean"]:
        sys.stdout.write(lean_rows(list(profile_table())))
    elif sys.argv[1:] == ["--lean-floors"]:
        sys.stdout.write(lean_floors(list(profile_table())))
    elif sys.argv[1:] == ["--csv"]:
        out = csv.writer(sys.stdout, lineterminator="\n")
        out.writerow(["mode", "tag", "radix", "payload_bytes", "width",
                      "ideal_1", "ideal_512", "ideal_131072",
                      "finite_1", "finite_512", "finite_131072",
                      "upper_1", "upper_512", "upper_131072",
                      "exponent_1", "exponent_512", "exponent_131072"])
        out.writerows(profile_table())
    else:
        unittest.main()
