"""The table of Shufflemath/HumanTime/HandNumbers.lean is what `hands_numbers.py` finds, and its factors are as stated."""
import pathlib
import sys
import unittest
from concurrent.futures import ProcessPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "dev/human_shuffle_planner"))
import hands_numbers  # noqa: E402


class TestHandsNumbers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        hands_numbers.dimensions()
        with ProcessPoolExecutor(4) as pool:
            cls.found = dict(zip(range(101, 1001), pool.map(hands_numbers.row, range(101, 1001), chunksize=8)))

    def test_table(self):
        text = (ROOT / "Shufflemath/HumanTime/HandNumbers.lean").read_text()
        for a in range(101, 1001, 50):
            table = text.split(f"def from{a} : List Row := ", 1)[1].split("\n\n", 1)[0]
            self.assertEqual(eval(table), [tuple(self.found[n][1:]) for n in range(a, a + 50)])
        text = (ROOT / "Shufflemath/HumanTime/HandNeeds.lean").read_text()
        self.assertEqual(eval(text.split("def needs : List (List (ℕ × ℕ)) := ", 1)[1].split("\n\n", 1)[0]), hands_numbers.needs(self.found))

    def test_factors(self):
        most = lambda a, b: max(self.found[n][0] for n in range(a, b + 1))
        self.assertEqual((most(101, 250), most(251, 400), most(401, 600), most(601, 800), most(801, 1000)), (53, 92, 150, 218, 420))
        self.assertEqual([self.found[n][0] for n in range(150, 1001, 50)], [25, 27, 31, 44, 50, 66, 83, 91, 111, 118, 141, 167, 191, 202, 210, 260, 312, 392])

    def test_partners(self):
        for p in range(2, 22):
            for b in range(p):
                if b * p % 2 == 0:
                    for i in range(p):
                        self.assertEqual(sum(hands_numbers.partners(p, b, i, j) for j in range(p)), b)


if __name__ == "__main__":
    unittest.main()
