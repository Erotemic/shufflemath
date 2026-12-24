"""Brute-force checks of the 2026-12-23 charged-cuts lower bound."""
import random
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from math import log2
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "dev/human_shuffle_planner")]

import adjacency_lower_bound as LB  # noqa: E402
from experiments.human_shuffle.plancherel import d  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402


def words(s):
    """All 2^s forward-GSR outcomes; out[position] = starting position."""
    for w in product((0, 1), repeat=s):
        nxt = [0, w.count(0)]
        out = []
        for x in w:
            out.append(nxt[x])
            nxt[x] += 1
        yield tuple(out)


def riffled(law, lo, s):
    new = {}
    for deck, pr in law.items():
        for o in words(s):
            e = deck[:lo] + tuple(deck[lo + y] for y in o) + deck[lo + s:]
            new[e] = new.get(e, 0) + pr / 2 ** s
    return new


def profile(name="reference_constant_time"):
    return load_profile(str(ROOT / f"examples/profiles/{name}.json"))


class LowerBound(unittest.TestCase):
    def test_gap_transition_is_doubly_stochastic(self):
        for s in range(2, 11):
            row, col = [0] * (s - 1), [0] * (s - 1)
            for o in words(s):
                for g in range(s - 1):
                    if o[g + 1] == o[g] + 1:
                        row[o[g]] += 1
                        col[g] += 1
            self.assertEqual(set(row) | set(col), {2 ** (s - 1) + 1})

    def test_antisymmetric_statistics_halve_exactly(self):
        rng = random.Random(0)
        for s in range(2, 9):
            f = {(a, b): rng.randint(-9, 9) for a in range(s) for b in range(a)}
            f.update({(b, a): -v for (a, b), v in list(f.items())})
            total = sum(f[o[g], o[g + 1]] for o in words(s) for g in range(s - 1))
            start = sum(f[g, g + 1] for g in range(s - 1))
            self.assertEqual(F(total, 2 ** s), F(start, 2))

    def test_potential_charges_on_random_scripts(self):
        rng = random.Random(3)

        def potential(law, sizes, K):
            tot, lo = 0.0, 0
            for s in sizes:
                for g in range(lo, lo + s - 1):
                    phi = sum(p for e, p in law.items() if e[g + 1] == e[g] + 1)
                    tot += log2(1 + phi * (2 ** K - 1))
                lo += s
            return tot

        for _ in range(150):
            n, K = rng.randint(3, 5), rng.choice([1, 3, 8, 20])
            law, sizes = {tuple(range(n)): 1.0}, [n]
            for _ in range(6):
                before, kind = potential(law, sizes, K), rng.choice("crrs")
                i = rng.randrange(len(sizes))
                if kind == "s":
                    if len(sizes) < 2:
                        continue
                    pick = rng.sample(range(len(sizes)), 2)
                    order = pick + [x for x in range(len(sizes)) if x not in pick]
                    pos = [y for x in order
                           for y in range(sum(sizes[:x]), sum(sizes[:x + 1]))]
                    law = {tuple(e[y] for y in pos): p for e, p in law.items()}
                    sizes = [sizes[pick[0]] + sizes[pick[1]]] + [
                        sizes[x] for x in order[2:]]
                    charge = 0
                elif sizes[i] < 2:
                    continue
                elif kind == "c":
                    k = rng.randint(1, sizes[i] - 1)
                    sizes[i:i + 1] = [k, sizes[i] - k]
                    charge = K
                else:
                    law = riffled(law, sum(sizes[:i]), sizes[i])
                    charge = sizes[i] - 1
                self.assertLessEqual(before - potential(law, sizes, K),
                                     charge + 1e-9)

    def test_never_exceeds_a_feasible_single_pile_plan(self):
        prof = profile()
        for n in range(2, 51, 4):
            for eps in (F(1, 100), F(1, 1000)):
                r = next(r for r in range(1, 40) if d(n, r) <= eps)
                self.assertLessEqual(LB.adjacency_lower_bound(prof, n, eps)[0], 3 * r)

    def test_headline_values(self):
        prof = profile()
        for n, eps, want in ((500, F(1, 1000), 400), (500, F(1, 100), 396),
                             (200, F(1, 1000), 128)):
            self.assertEqual(LB.adjacency_lower_bound(prof, n, eps)[0], want)


if __name__ == "__main__":
    unittest.main()
