"""The C search for small decks against the Python oracle, and the optima it proves."""
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT)]

from experiments.human_shuffle import small_decks  # noqa: E402
from experiments.human_shuffle.native import compiled  # noqa: E402
from experiments.human_shuffle.oracle import exact_min_time  # noqa: E402
from experiments.human_shuffle.planner import plan  # noqa: E402
from experiments.human_shuffle.profile import load_profile, synthetic_profile  # noqa: E402


@unittest.skipIf(compiled(small_decks.SOURCE) is None, "no C compiler")
class SmallDecks(unittest.TestCase):
    def test_agrees_with_the_python_oracle(self):
        """Prices that make cuts, moves and small piles worth using, and small hands."""
        kinds = set()
        for n, cap, prices, eps, below in (
                (3, 3, {"riffle": "3", "cut": "2", "stack": "2", "move_chunk": "1"}, F(1, 50), 22),
                (4, 4, {"riffle": "5", "cut": "1", "stack": "1", "move_chunk": "1"}, F(1, 5), 21),
                (4, 4, {"riffle": "5", "cut": "1", "stack": "1"}, F(1, 5), 21),
                (4, 2, {"riffle": "3", "cut": "1", "stack": "1", "move_chunk": "1/2"}, F(2, 5), 16),
                (4, 3, {"riffle": "1 + s", "cut": "1/2", "stack": "1/2 + t/4"}, F(3, 10), 16),
                (5, 5, {"riffle": "s", "cut": "1", "stack": "1", "move_chunk": "1"}, F(1, 3), 14)):
            prof = synthetic_profile("t", cap, prices)
            fast = small_decks.search(prof, n, eps, F(below))
            slow = exact_min_time(prof, n, eps, allow_swap="move_chunk" in prices,
                                  limit=F(below) - F(1, 1000))
            self.assertIsNotNone(fast)
            self.assertEqual(fast.cost, slow and slow[0], (n, cap, prices))
            if slow:
                self.assertLessEqual(fast.tv, eps)
                kinds |= {op for op, _ in fast.path}
        self.assertLessEqual({"riffle", "cut", "stack"}, kinds)

    def test_plain_riffling_is_optimal(self):
        prof = load_profile(str(ROOT / "examples/profiles/reference_constant_time.json"))
        for n, eps, passes, least in ((4, 1000, 11, 0.00113), (5, 100, 7, 0.0185),
                                      (6, 100, 8, 0.0155)):
            res = plan(prof, n, F(1, eps), exact_max_n=6)
            self.assertEqual((res.status, res.incumbent_seconds), ("OPTIMAL", 3 * passes))
            self.assertEqual([a.kind for a in res.actions], ["riffle"] * passes)
            got = small_decks.search(prof, n, F(1, eps), F(3 * passes), seed=7)
            self.assertIsNone(got.cost)
            self.assertGreater(got.tv, least)


if __name__ == "__main__":
    unittest.main()
