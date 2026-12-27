"""Check the hook bounds and reproduce the arithmetic in the single-route Lean tables."""
import io
import sys
import unittest
from contextlib import redirect_stdout
from fractions import Fraction as F
from math import comb, factorial, prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "dev/human_shuffle_planner"))
import pile_numbers as pn  # noqa: E402


class TestPileNumbers(unittest.TestCase):
    def test_hook_base(self):
        for p in (1, 4, 10, 11, 20):
            for cap in (0, 1, 7, 110, 223, 250, 580):
                b = pn.hook_base(p, cap)
                if cap:
                    self.assertLess((b - 1) ** cap, prod(range(p, p + cap)))
                row = 1
                for m in range(cap + 1):
                    self.assertLessEqual(row, b ** m)
                    row *= p + m

    def test_partial_groups(self):
        # Both ends of the range can fall inside a group of ten.
        n, p = 53, 4
        rounded = {j: (1, 0) for j in pn.sizes(n)}
        for low in (0, 7, 15, 28, 51, 52):
            high, cap, base, via = pn.high_degrees(n, p, low, rounded)
            self.assertLessEqual(base ** n, pn.val(high) * factorial(n))
            for k in range(low + 1, n + 1):
                j = via[k // 10]
                if k >= n - cap:
                    self.assertEqual(j, n)
                else:
                    self.assertLessEqual(k, j)
                    self.assertLessEqual(k * (j - k), (n - k) ** 2)
                    self.assertLessEqual(j - k + 1, pn.val(high) * comb(j, k))

    def test_missing_middle_trace(self):
        # Only the full trace is available. J = 50 fails the overlap
        # condition for the group containing k = 29, so stop before it.
        _, cap, _, via = pn.high_degrees(50, 3, 9, {50: (1, 0)})
        self.assertGreaterEqual(cap, 30)
        self.assertEqual(set(via.values()), {50})

    def test_lean_tables(self):
        for name, rows, low, top in [
            ("FourPiles", [(4, [12, 12, 13, 13])], None, {}),
            ("FiveHundred", [(10, [5] * 10)], None, {3: F(1, 331776)}),
            ("FiveHundredThree", [(8, [4] * 9 + [5, 5]), (3, [4] * 10 + [5])], 109,
             {1: F(2525, 10**6), 2: F(7042, 10**7), 3: F(5371, 10**8)}),
        ]:
            with self.subTest(name=name):
                n = sum(m * sum(row) for m, row in rows)
                p = sum(m for m, _ in rows)
                buf = io.StringIO()
                with redirect_stdout(buf):
                    pn.numbers(n, p, pn.traces(rows, pn.sizes(n)), range(2, 6), low=low, top=top)
                lean = (ROOT / "Shufflemath/HumanTime" / (name + ".lean")).read_text()
                fields = buf.getvalue().strip().split("\n\n")
                low, cap, base = (int(x.split(" = ")[1]) for x in fields[0].split(", "))
                self.assertIn(f"(viaOf {low} viaLow viaHigh) {base} evHigh {low} {cap} far", lean)
                for block in fields[1:]:
                    self.assertIn(block, lean)


if __name__ == "__main__":
    unittest.main()
