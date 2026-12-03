"""Tests for the reproducible timing analysis (task 7.3/7.4)."""
import unittest

from experiments.timing_schema import make_synthetic_fixture
from experiments.timing_analysis import (
    action_costs, session_summaries, protocol_predictions,
    feasibility_flags, uncertainty_bounds, summarize, render_markdown_report,
)


class TestAnalysis(unittest.TestCase):
    def setUp(self):
        self.recs = make_synthetic_fixture()

    def test_action_costs_partitions_rows(self):
        actions = action_costs(self.recs)
        self.assertEqual(sum(a.n_rows for a in actions), len(self.recs))
        self.assertEqual(actions[0].action, "cut_resplit")  # sorted
        self.assertEqual(actions[0].n_failures, 0)

    def test_session_summaries_roll_up(self):
        sessions = session_summaries(self.recs)
        self.assertEqual(len(sessions), 1)
        self.assertEqual(sessions[0].session_id, "syn-sess-1")
        self.assertEqual(sessions[0].failed_rows, 1)
        self.assertEqual(sessions[0].retry_total, 1)
        self.assertAlmostEqual(sessions[0].total_elapsed_s, 117.70, places=2)

    def test_protocol_predictions(self):
        protocols = protocol_predictions(self.recs)
        self.assertEqual(len(protocols), 1)
        p = protocols[0]
        self.assertEqual(p.protocol_id, "syn-protocol-1")
        self.assertEqual(p.successful, 0)
        self.assertEqual(p.failed, 1)

    def test_feasibility_flags_flag_failed_session(self):
        flags = feasibility_flags(self.recs)
        self.assertEqual(len(flags), 1)
        self.assertTrue(flags[0]["flag"])

    def test_uncertainty_bounds(self):
        unc = uncertainty_bounds(self.recs)
        self.assertIn("local", unc)
        self.assertIn("cut_resplit", unc)
        self.assertIn("protocol", unc)
        for vals in unc.values():
            self.assertEqual(vals["n"], 1)
            self.assertEqual(vals["min_s"], vals["max_s"])

    def test_summarize_has_required_sections(self):
        summary = summarize(self.recs)
        for key in ("n_rows", "actions", "sessions", "protocols", "feasibility", "uncertainty"):
            self.assertIn(key, summary)
        self.assertEqual(summary["n_rows"], 3)

    def test_markdown_report_contains_key_sections(self):
        report = render_markdown_report(self.recs)
        self.assertIn("Per-action cost", report)
        self.assertIn("Sessions", report)
        self.assertIn("Protocols", report)
        self.assertIn("Feasibility", report)
        self.assertIn("Synthetic/example", report)


if __name__ == "__main__":
    unittest.main()
