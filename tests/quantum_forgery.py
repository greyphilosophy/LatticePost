"""Differential checks on a toy four-address game. No lattice arithmetic."""

from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main


def mix(v):
    a, b, c, d = v
    return ((a+b+c+d)/2, (a-b+c-d)/2, (a+b-c-d)/2, (a-b-c+d)/2)


def probe(read):
    """Phase query followed by interference, then a classical measurement."""
    state = mix(tuple(F((-1)**read(i), 2) for i in range(4)))
    return tuple(x*x for x in state)


def lookup(view, base, index):
    return next((z for i, z in view if i == index), base[index])


def digest(frame):
    return frame % 2


def terminal(base, view, past, frame, seed, box, norm, hints, index):
    """Return the full, ordinary, charged collision and plain pair verdicts."""
    matching = [m for m, suffix in past if suffix == index % 2]
    old = next((m for m in matching if digest(m) == digest(frame)), None)
    pair = old is not None and old != frame
    local = lookup(view, base, index)
    full = frame not in matching and box and norm and hints and seed == local
    passed = old is None and box and norm and hints and seed == base[index]
    return full, passed, full and pair, pair


def toy_scores(col):
    """Exhaust all tables, measured arms and two trial coins for one column."""
    totals = [F(0)]*4
    for base in product(range(4), repeat=4):
        for first, weight in enumerate(probe(base.__getitem__)):
            if not weight:
                continue
            for coins in product(range(2), repeat=2):
                issued = []
                current = list(base)
                view = []
                for i, coin in enumerate(coins):
                    m = (first+i) % 2
                    # Force a retry in just one member of the middle cell.
                    # This makes the structured and resampled laws distinguishable.
                    if coin != (col+i) % 2 or (col == 1 and i == 0):
                        continue
                    address = 2*m + col % 2
                    seed = (col+2*i) % 4
                    current[address] = seed
                    view.insert(0, (address, seed))
                    issued.insert(0, (m, address % 2))
                    break
                # Compare a materialized simulator with a read-only client.
                measured = probe(current.__getitem__)
                routed = probe(lambda j: lookup(view, base, j))
                assert measured == routed
                for j, branch in enumerate(measured):
                    if not branch:
                        continue
                    frame = 2 + j % 2
                    address = 2*digest(frame) + first % 2
                    candidate = (j + first) % 4
                    checks = terminal(base, view, issued, frame, candidate,
                                      True, True, True, address)
                    assert checks[0] == (candidate == current[address])
                    for k, verdict in enumerate(checks):
                        totals[k] += weight*branch*verdict
    return tuple(x/(4**4 * 2**2) for x in totals)


class QuantumForgery(TestCase):
    def test_repeated_overrides_preserve_interference(self):
        base = (0, 0, 0, 0)
        view = [(1, 1), (3, 1), (1, 2)]
        self.assertEqual(probe(base.__getitem__), (1, 0, 0, 0))
        self.assertEqual(probe(lambda j: lookup(view, base, j)), (0, 1, 0, 0))
        self.assertNotEqual(probe(lambda j: lookup(view[::-1], base, j)), (0, 1, 0, 0))

    def test_freshness_tracks_only_issued_frame_and_commitment(self):
        base = (0, 1, 2, 3)
        for past, view in [([], []), ([(0, 0)], [(0, 2)]),
                           ([(1, 1), (0, 0)], [(3, 2), (0, 2)]),
                           ([(2, 0), (0, 0)], [(0, 1), (0, 2)])]:
            for m, c, seed, box, norm, hints in product(
                    range(4), range(2), range(4), range(2), range(2), range(2)):
                addr = 2*digest(m) + c
                full, ordinary, charged, pair = terminal(
                    base, view, past, m, seed, box, norm, hints, addr)
                self.assertEqual(full, ordinary + charged)
                self.assertLessEqual(charged, pair)
                if (m, c) in past:
                    self.assertFalse(full)

    def test_failed_request_and_new_commitment(self):
        base = (0, 1, 2, 3)
        def verdict(issued, view, m, address):
            return terminal(base, view, issued, m, lookup(view, base, address),
                            True, True, True, address)
        # An earlier rejection leaves both lists empty.
        self.assertEqual(verdict([], [], 0, 0), (True, True, False, False))
        past, view = [(0, 0)], [(0, 2)]
        self.assertEqual(verdict(past, view, 0, 0), (False, False, False, False))
        self.assertEqual(verdict(past, view, 0, 1), (True, True, False, False))
        self.assertEqual(verdict(past, view, 2, 0), (True, False, True, True))
        self.assertEqual(verdict(past, view, 2, 1), (True, True, False, False))

    def test_whole_seed_and_box(self):
        # Equal low bits would give the same phase. The verifier compares both bits.
        base = (2, 0, 0, 0)
        for seed, box, accepted in [(0, True, False), (2, False, False), (2, True, True)]:
            self.assertEqual(terminal(base, [], [], 0, seed, box, True, True, 0),
                             (accepted, accepted, False, False))

    def test_one_lift_for_the_entire_run(self):
        scores = [toy_scores(col) for col in range(6)]
        cells = ((0,), (1, 2, 3), (4, 5))

        def lift(col, coin):
            cell = next(c for c in cells if col in c)
            return cell[coin % len(cell)]

        def game(columns):
            full, passed, charged, pairs = (
                sum(scores[col][j] for col in columns)/len(columns) for j in range(4))
            ordinary = sum(scores[lift(col, coin)][1]
                           for col in columns for coin in range(6))/(6*len(columns))
            self.assertEqual(full, charged+passed)
            self.assertGreater(charged, 0)
            self.assertLess(charged, pairs)
            return full, passed, charged, ordinary, (1+full-ordinary)/2

        u, v, c, lifted, no = game(range(6))
        s, forwarded, _, ordinary, yes = game([0, 1, 1, 5])
        self.assertEqual(v, lifted)
        self.assertEqual(u, c+lifted)
        self.assertNotEqual(forwarded, ordinary)
        self.assertEqual(s, ordinary+2*(yes-no)+c)
        self.assertLessEqual(s, ordinary+2*abs(yes-no)+c)


if __name__ == "__main__":
    main()
