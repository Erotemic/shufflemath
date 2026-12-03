"""End-to-end tests for the recommendation CLI (task 8)."""
import io
import json
import unittest
from contextlib import redirect_stdout

from experiments.recommend_cli import (
    EXAMPLES, recommend, render_json, render_report, build_protocol_steps,
    pareto_frontier,
)


from fractions import Fraction

_EXAMPLE_CACHE = {}


def _cached_recommend(ex):
    N, m, sizes, max_len, rlo, rhi, slo, shi, epsilon = EXAMPLES[ex]
    key = ex
    if key not in _EXAMPLE_CACHE:
        _EXAMPLE_CACHE[key] = recommend(
            N, m, sizes, max_len, rlo, rhi, slo, shi, Fraction(epsilon), "unit")
    return _EXAMPLE_CACHE[key], (N, m, sizes, epsilon)


class TestExamples(unittest.TestCase):
    def test_all_examples_define_feasible_regions(self):
        # Every documented example (40/52/60/99) must produce at least one
        # feasible candidate at its declared epsilon target.
        for ex in EXAMPLES:
            rec, _ = _cached_recommend(ex)
            self.assertTrue(rec["feasible"], f"example {ex} reported infeasible")
            self.assertGreater(rec["feasible_count"], 0)

    def test_99_example_matches_certified_certificate(self):
        # The 99-card example uses the certified reduced-chain + product TV;
        # the selected candidate's budget must be below epsilon.
        rec, (N, m, sizes, epsilon) = _cached_recommend(99)
        self.assertLess(rec["selected"]["budget"], Fraction(epsilon))

    def test_custom_config_runs(self):
        rec = recommend(99, 50, (25,), 3, 16, 16, 16, 16,
                        Fraction(1, 1000), "unit")
        self.assertTrue(rec["feasible"])


class TestRendering(unittest.TestCase):
    def test_steps_carry_full_protocol(self):
        rec, (N, m, sizes, epsilon) = _cached_recommend(99)
        sel = rec["selected"]
        steps = build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"])
        actions = [s["action"] for s in steps]
        self.assertEqual(actions[0], "setup")
        self.assertEqual(actions[-1], "finish")
        self.assertIn("exchange", actions)
        self.assertIn("local_riffle", actions)

    def test_json_report_exports(self):
        rec, (N, m, sizes, epsilon) = _cached_recommend(99)
        sel = rec["selected"]
        steps = build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"])
        payload = render_json(rec, N, m, sizes, epsilon, "unit", "example-99",
                             True, "fixed", None, steps)
        self.assertEqual(payload["example"], "example-99")
        self.assertEqual(payload["synthetic"], True)
        self.assertEqual(payload["empirical_status"], "unavailable")
        self.assertIn("selected", payload)
        self.assertEqual(payload["selected"]["r"], sel["r"])
        self.assertEqual(payload["selected"]["s"], sel["s"])
        # Machine-readable JSON must serialize without error (the export path).
        json.dumps(payload)

    def test_text_report_contains_required_sections(self):
        rec, (N, m, sizes, epsilon) = _cached_recommend(99)
        lines = render_report(rec, N, m, sizes, epsilon, "unit", "example-99",
                              True, "fixed", None)
        text = "\n".join(lines)
        for section in ("Ordered physical steps", "Final recombination",
                        "Comparison + Pareto choices", "Model / status",
                        "Caveats"):
            self.assertIn(section, text)

    def test_pareto_frontier_is_strictly_decreasing_in_budget(self):
        rec, _ = _cached_recommend(99)
        frontier = rec["frontier"]
        self.assertGreaterEqual(len(frontier), 2)
        for i in range(1, len(frontier)):
            self.assertLess(frontier[i]["budget"], frontier[i - 1]["budget"])

    def test_synthetic_label_flag(self):
        rec, (N, m, sizes, epsilon) = _cached_recommend(99)
        sel = rec["selected"]
        steps = build_protocol_steps(N, m, sel["seq"], sel["r"], sel["s"])
        payload = render_json(rec, N, m, sizes, epsilon, "unit", "example-99",
                             True, "fixed", None, steps)
        self.assertTrue(payload["synthetic"])
        self.assertEqual(payload["empirical_status"], "unavailable")

    def test_infeasible_config_reports_not_feasible(self):
        rec = recommend(40, 20, (15,), 1, 1, 1, 1, 1,
                        Fraction(1, 1000), "unit")
        self.assertFalse(rec["feasible"])
        self.assertEqual(rec["feasible_count"], 0)


if __name__ == "__main__":
    unittest.main()
