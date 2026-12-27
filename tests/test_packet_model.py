import unittest
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

from experiments.human_shuffle.clumpy import one_pass
from experiments.human_shuffle.packets import packet_law, packet_obstruction, tagged_tv
from experiments.human_shuffle.tv import forward_noise, word_positions
from experiments.quality_data import QualityRecord, fit_clumpiness, parse_tsv


class TestPacketModel(unittest.TestCase):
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
