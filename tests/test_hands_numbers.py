"""The table of Shufflemath/HumanTime/HandOfFifty.lean is what `hands_numbers.py` finds, and its factors are as stated."""
import pathlib
import re
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "dev/human_shuffle_planner"))
import hands_numbers  # noqa: E402


class TestHandsNumbers(unittest.TestCase):
    def test_table(self):
        text = (ROOT / "Shufflemath/HumanTime/HandOfFifty.lean").read_text()
        table = text.split("def numbers", 1)[1].split("]", 1)[0]
        rows = [tuple(map(int, x.split(","))) for x in re.findall(r"\((\d[\d, ]*)\)", table)]
        self.assertEqual(len(rows), 150)
        found = [hands_numbers.row(n) for n in range(101, 251)]
        self.assertEqual([x[1:] for x in found], rows)
        self.assertEqual((max(x[0] for x in found[:100]), max(x[0] for x in found)), (94, 141))

    def test_full_hands(self):
        self.assertEqual([hands_numbers.row(n)[0] for n in (150, 200, 250, 300)], [31, 34, 54, 70])


if __name__ == "__main__":
    unittest.main()
