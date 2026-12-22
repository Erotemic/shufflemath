#!/usr/bin/env python3
"""CLI/API shim for the Plancherel routing trace certificate.

The bound machinery moved into the library at
``experiments/human_shuffle/plancherel.py`` so the planner can wire the
family in as a candidate (2026-12-22 review step 2).  This shim preserves
the original entry points:

    python3 dev/human_shuffle_planner/plancherel_routing_bound.py --n 500

and re-exports every public name, so
``tests/test_plancherel_routing_bound.py`` keeps validating the same code
through this path.  Derivation and author: Claude Opus 5.6, 2026-12-22,
docs/planning/proof-strategies/2026-12-22-plancherel-routing-certificate.md.
"""
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "experiments")]

from experiments.human_shuffle.plancherel import (  # noqa: F401,E402
    BITS, ONE, RoutingBound, best_plan, d, dim_lower_hook, h1_exact, h2_exact,
    h_exact_constant, min_dim_lower, min_dim_lower_hook, mul_up, v_min,
    plan_plancherel_routing, sqrt_up, trace_upper, up, _fmt_r,
    _mixed_passes, _relaxed_worst_prod_factorial, _row_poly,
)

if __name__ == "__main__":
    from experiments.human_shuffle.plancherel import main
    main()