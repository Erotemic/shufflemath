"""Independent checks of the colored-draw bound, from literal permutations to a physical plan."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial, prod
from pathlib import Path
import unittest

from experiments.human_shuffle.colored_draws import (
    color_ratios, domination, draw_certificate, first_layer, high_degree_chi2, middle_layer,
    pair_chi2, pair_retained, source_variances)
from experiments.human_shuffle.observations import table_probability
from experiments.human_shuffle.output_piles import balanced_outputs, fixed_outputs
from experiments.human_shuffle.probability import position_counts
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.schedule import schedule
from experiments.human_shuffle.tv import point_mass, riffle_step

REF = load_profile(Path(__file__).resolve().parents[1] / "examples/profiles/reference_constant_time.json")


def noise(s, r):
    law = point_mass(tuple(range(s)))
    for _ in range(r):
        law = riffle_step(law, 0, s)
    return law


def apply_colors(order, colors):
    word = [0] * len(order)
    for i, old in enumerate(order):
        word[old] = colors[i]
    return tuple(word)


def chi2(masses, reference):
    return sum(p*p/reference[key] for key, p in masses.items()) - 1


def collapsed_counts(cell):
    """Exact three-source, one-output ideal allocation law by local convolution."""
    from math import comb
    packet = Counter()
    for i in range(cell+1):
        for j in range(cell+1-i):
            row = (i, j, cell-i-j)
            packet[row] = prod(comb(cell, x) for x in row)
    counts = Counter({(0, 0, 0): 1})
    for _ in range(3):
        new = Counter()
        for a, w in counts.items():
            for b, v in packet.items():
                new[tuple(x+y for x, y in zip(a, b))] += w*v
        counts = new
    total = sum(counts.values())
    return {a: F(w, total) for a, w in counts.items()}


class TestColoredDraws(unittest.TestCase):
    def test_marked_card_positions(self):
        for s in (1, 3, 5):
            for r in (0, 1, 3):
                counts = position_counts(s, r)
                orders = noise(s, r)
                for i, j in product(range(s), repeat=2):
                    self.assertEqual(F(counts[i][j], 1 << (s*r)),
                                     sum(w for o, w in orders.items() if o[i] == j))

    def test_conditional_pair_given_all_labels(self):
        # Condition on the entire recorded assignment, including every
        # other card, and count the completions giving a shared fine pile.
        for groups in ((3,), (1, 2), (1, 1, 1), (2, 2), (1, 1, 2)):
            labels = [j for j, g in enumerate(groups) for _ in range(2 * g)]
            totals, hits = Counter(), Counter()
            for order in permutations(range(len(labels))):
                key = tuple(labels[i] for i in order)
                totals[key] += 1
                hits[key] += order[0] // 2 == order[1] // 2
            mean = F(1, len(labels) - 1)
            var = 0
            for key, count in totals.items():
                p = F(hits[key], count)
                self.assertEqual(p, F(key[0] == key[1], 2 * groups[key[0]] - 1))
                var += count * (p - mean)**2
            self.assertEqual(var / sum(totals.values()) / (mean * (1 - mean)), pair_retained(2, groups))
        self.assertEqual(pair_retained(50, (1, 1, 8)), F(569, 2565))
        for groups in ((), (1,), (2, 0)):
            with self.assertRaises(ValueError):
                pair_retained(50, groups)

    def test_pair_projection_and_high_degrees(self):
        # The centered number of pairs from the same source is the exact
        # degree-two projection on a uniform sample. Test its squared norm.
        for cell in (2, 4, 6, 8):
            masses = collapsed_counts(cell)
            ref = {a: table_probability(tuple((x, 3*cell-x) for x in a)) for a in masses}
            self.assertEqual(sum(ref.values()), 1)
            pairs = {a: sum(x*(x-1) for x in a) for a in masses}
            mean = sum(w*pairs[a] for a, w in ref.items())
            var = sum(w*(pairs[a]-mean)**2 for a, w in ref.items())
            delta = sum(w*(pairs[a]-mean) for a, w in masses.items())
            low = pair_chi2(3, cell, 1)
            self.assertEqual(delta**2 / var, low)
            self.assertLessEqual(chi2(masses, ref) - low, high_degree_chi2(3, cell))

    def test_three_color_average_and_reversal(self):
        self.assertEqual(color_ratios(50, 3), (F(2, 49), F(3, 1175)))
        for labels in ("00111", "01222", "001122"):
            s = len(labels)
            orders = noise(s, 2)
            words = set(permutations(labels))
            ref = {w: F(1, len(words)) for w in words}
            raw, even = F(0), F(0)
            for w in words:
                masses, sym = Counter(), Counter()
                for order, mass in orders.items():
                    y = apply_colors(order, w)
                    masses[y] += mass
                    sym[y] += mass / 2
                    sym[apply_colors(order[::-1], w)] += mass / 2
                raw += chi2(masses, ref)
                even += chi2(sym, ref)
            a, b = source_variances(s, 2, len(set(labels)))
            self.assertLessEqual(raw / len(words), a)
            self.assertLessEqual(even / len(words), b)

    def test_without_replacement_domination(self):
        margins = (2, 2, 3)
        for n in range(8):
            words = Counter(w[:n] for w in permutations("0011222"))
            def iid(w):
                return prod(F(margins[int(x)], 7) for x in w)
            self.assertEqual(max(F(c, factorial(7)) / iid(w) for w, c in words.items()), domination(margins, n))

    def test_middle_observations(self):
        for labels in ("001122", "001111"):
            margins = tuple(Counter(labels).values())
            for r in (2, 3):
                law = noise(6, r)
                colors, counts = middle_layer(3, margins, r)
                for merged, limit in ((False, colors), (True, counts)):
                    masses, ref = Counter(), Counter()
                    for order in permutations(range(6)):
                        w = apply_colors(order, labels)
                        if merged:
                            w = tuple(tuple(sorted(w[i:i+2])) for i in (0, 2, 4))
                        masses[w] += law.get(order, F(0))
                        ref[w] += F(1, factorial(6))
                    self.assertLessEqual((1 + chi2(masses, ref))**3 - 1, limit)

    def test_all_two_output_allocations(self):
        # Enumerate 6^6 choices of source and middle orders on nine cards.
        # Track both output sets jointly under all four uniform/finite choices.
        dist = noise(3, 2)
        orders = list(permutations(range(3)))
        weights = {a: prod(int(dist[o] * 64) for o in a) for a in product(orders, repeat=3)}
        laws = [Counter() for _ in range(4)]
        ordered = Counter()
        for source, u in weights.items():
            for middle, v in weights.items():
                piles = tuple(tuple(3*row[col] + source[row[col]][j] for j, row in enumerate(middle))
                              for col in (0, 1))
                ordered[piles] += u*v
                seen = tuple(tuple(sorted(row)) for row in piles)
                for law, w in zip(laws, (1, u, v, u*v)):
                    law[seen] += w
        def normalized(law):
            total = sum(law.values())
            return {y: F(w, total) for y, w in law.items()}

        ideal, first, middle, both = map(normalized, laws)
        src, avg = first_layer(3, (1, 1, 1), 2)
        raw, cnt = middle_layer(3, (1, 1, 1), 2)
        self.assertLessEqual(chi2(first, ideal), avg)
        self.assertLessEqual(chi2(middle, ideal), cnt)
        self.assertEqual(sum((first[y]-q)*(middle[y]-q)/q for y, q in ideal.items()), 0)
        cross = sum(abs(both[y]-first[y]-middle[y]+q) for y, q in ideal.items())
        self.assertLessEqual(cross**2, src*raw)
        # Finish each output separately. Compare every ordered draw with
        # its probability under this same route with perfect local mixing.
        finish = {order: int(w*512) for order, w in noise(3, 3).items()}
        for side in (0, 1):
            new = Counter()
            for piles, weight in ordered.items():
                for order, w in finish.items():
                    out = list(piles)
                    out[side] = tuple(piles[side][i] for i in order)
                    new[tuple(out)] += w*weight
            ordered = new
        distance = sum(max(F(0), v - ideal[tuple(tuple(sorted(row)) for row in y)] / 36)
                       for y, v in normalized(ordered).items())
        cert = draw_certificate(3, 1, 2, 2, 2, 3)
        self.assertLessEqual(distance, cert.finite)
        self.assertLess(cert.finite, 1)

    def test_order_error_inputs(self):
        # Inputs to DrawOrderExamples.lean, rounded outwards to 10^-9.
        # Recheck both the exact certificate and the squared inequality.
        for batches, billionths, target in (
                ((8, 9, 11), (29419838, 31611351, 14217256, 35632946), F(91325, 10**6)),
                ((7, 8, 9), (29419838, 111948256, 75486374, 145191067), F(291104, 10**6))):
            cert = draw_certificate(10, 5, 2, *batches)
            bounds = tuple(F(v, 10**9) for v in billionths)
            for exact, upper in zip((cert.ideal, cert.singles, cert.interaction, cert.finish), bounds):
                self.assertLessEqual(exact, upper)
            ideal, singles, interaction, finish = bounds
            room = target - ideal - interaction
            self.assertGreaterEqual(room, 0)
            self.assertLessEqual(singles**2 * (1 + 4 * finish**2) + finish**2, room**2)

    def test_fixed_player_routines(self):
        for denominator, a, b, d, passes, seconds, upper in (
                (10, 8, 9, 11, 192, 1151, F(91325, 10**6)), (3, 7, 8, 9, 168, 1079, F(291104, 10**6))):
            result = fixed_outputs(REF, 500, 100, F(1, denominator))
            self.assertEqual(result.batches, (10, 5, 2, a, b, d))
            self.assertEqual(result.passes, passes)
            self.assertLessEqual(result.tv_upper, upper)
            run = result.execution
            self.assertEqual(run.total_seconds, seconds)
            self.assertEqual(max(len(step.layout_after) for step in run.steps), 20)
            self.assertEqual(run.model, "ideal")
            self.assertEqual(run.breakdown(REF), dict(riffle=3*passes, cut=238, stack=238, carry=99, sample=0))
            self.assertEqual({s.action.kind for s in run.steps}, {"cut", "riffle", "stack"})
            self.assertEqual([s.action.args[1] for s in run.steps if s.action.kind == "riffle"],
                             [a]*10 + [b]*10 + [d]*2)
            # With identity permutations the final packet order is known.
            self.assertEqual(run.final_layout[0][:100],
                             tuple(50*i + 5*j + k for i in range(2) for j in range(10) for k in range(5)))
            parallel = schedule(run, 5, F(2))
            self.assertEqual(parallel.seconds, parallel.lower)
            self.assertEqual(parallel.seconds, 575 + 34 + 6*(a+b) + 3*d)

    def test_limits_and_one_output(self):
        self.assertIsNone(balanced_outputs(replace(REF, max_storage_piles=19), 500, 100, F(1, 10)))
        self.assertIsNone(balanced_outputs(REF, 500, 101, F(1, 10)))
        self.assertIsNone(balanced_outputs(REF, 500, 100, F(1, 10), max_passes=7))
        self.assertEqual(balanced_outputs(REF, 500, 45, F(1, 10)).batches[:3], (10, 5, 1))
        self.assertEqual(balanced_outputs(REF, 250, 100, F(1, 10)).passes, 104)


if __name__ == "__main__":
    unittest.main()
