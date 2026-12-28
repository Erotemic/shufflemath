import unittest
import subprocess
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path

from experiments.human_shuffle.clumpy import one_pass
from experiments.human_shuffle.holdout import binomial_lower, held_out, neighbours
from experiments.human_shuffle.packets import packet_law, packet_obstruction, run_orders, tagged_tv
from experiments.human_shuffle.probability import neighbour_tail
from experiments.human_shuffle.tv import forward_noise, word_positions
from experiments.quality_data import QualityRecord, fit_clumpiness, parse_tsv


class TestPacketModel(unittest.TestCase):
    def test_neighbour_tail(self):
        for n in range(1, 9):
            histogram = Counter(neighbours(d) for d in permutations(range(n)))
            for k in range(n+1):
                count = sum(v for j, v in histogram.items() if j >= k)
                self.assertEqual(neighbour_tail(n, k), F(count, factorial(n)))

    def test_binomial_coverage(self):
        for runs in range(1, 11):
            for alpha in (F(1, 20), F(1, 3)):
                lows = [binomial_lower(h, runs, alpha) for h in range(runs+1)]
                self.assertEqual(lows, sorted(lows))
                for h, low in enumerate(lows):
                    def tail(p):
                        return sum(comb(runs, j)*p**j*(1-p)**(runs-j) for j in range(h, runs+1))
                    if h:
                        self.assertLessEqual(tail(low), alpha)
                        self.assertGreater(tail(low+F(1, 2**24)), alpha)
                for p in (F(i, 20) for i in range(21)):
                    miss = sum(comb(runs, h)*p**h*(1-p)**(runs-h)
                               for h, low in enumerate(lows) if low > p)
                    self.assertLessEqual(miss, alpha)
        for args in [(-1, 2, F(1, 2)), (0, 0, F(1, 2)), (1, 1, F(0)), (1, 2, F(1))]:
            with self.assertRaises(ValueError):
                binomial_lower(*args)

    def test_held_out(self):
        root = Path(__file__).resolve().parents[1]
        path = root / "examples/profiles/runs.synthetic.tsv"
        records = parse_tsv(path.read_text())
        runs = run_orders(records, 2)
        self.assertEqual(runs[0], (4, 5, 0, 1, 2, 3))
        observed = held_out(runs, 5)
        self.assertEqual((observed.event.uniform, observed.hits), (F(1, 120), 5))
        self.assertEqual(observed.lower, binomial_lower(5, 5, F(1, 20)) - F(1, 120))
        changed = held_out(runs[:3] + [tuple(reversed(range(6)))]*5, 5)
        self.assertEqual(changed.event, observed.event)
        self.assertEqual((changed.hits, changed.lower), (0, 0))
        fixed = held_out([(0, 2, 1, 3)]*12, 10)
        self.assertEqual((fixed.event.tag, fixed.event.positions, fixed.hits), (0, (0,), 10))
        for args in [(records, 0), (records[:-1], 2), (records*2, 2)]:
            with self.assertRaises(ValueError):
                run_orders(*args)
        for k in [0, len(runs)]:
            with self.assertRaises(ValueError):
                held_out(runs, k)
        cmd = [sys.executable, "-m", "experiments.human_shuffle.packets", str(path),
               "--passes", "2", "--holdout-runs", "5"]
        out = subprocess.check_output(cmd, cwd=root, text=True)
        for token in ("Synthetic fixture", "5/5", "0.540946", "19/20", "1/120"):
            self.assertIn(token, out)
        self.assertNotIn("Independent replay", out)
        self.assertNotEqual(subprocess.run(cmd+["--radius", "1/2"], cwd=root,
                                          capture_output=True).returncode, 0)

    def test_same_rate_different_law(self):
        records = parse_tsv((Path(__file__).resolve().parents[1] / "examples/profiles/packets.synthetic.tsv").read_text())
        self.assertEqual(fit_clumpiness(records).q_hat, F(1, 2))
        law = packet_law(records)
        self.assertEqual(tagged_tv(law, 0, 20), F(5, 6))
        self.assertEqual(packet_obstruction(law, [0], 2, F(1, 10)), (0, F(5, 6) - F(19, 100)))
        self.assertEqual(packet_obstruction(law, [0], 2, F(1)), (0, 0))

    def test_transition_orientation(self):
        law = Counter({(2, 0, 1): 2, (0, 2, 1): 1})
        for tag in range(3):
            for r in range(4):
                counts = Counter()
                for steps in product(list(law.elements()), repeat=r):
                    deck = tuple(range(3))
                    for order in steps:
                        deck = tuple(deck[i] for i in order)
                    counts[deck.index(tag)] += 1
                self.assertEqual(tagged_tv(law, tag, r),
                                 sum(abs(F(counts[i], 3**r) - F(1, 3)) for i in range(3)) / 2)

    def test_gsr(self):
        self.assertEqual(word_positions((1, 0, 0, 1, 1)), (2, 0, 1, 3, 4))
        counts, den = one_pass(5, F(1, 2))
        self.assertEqual({k: F(v, den) for k, v in counts.items()}, dict(forward_noise(5)))

    def test_incomplete(self):
        for kind in ["word", "runs"]:
            with self.assertRaises(ValueError):
                packet_law([QualityRecord("x", kind, (1, 1), 5)])


if __name__ == "__main__":
    unittest.main()
