"""Compare the ordered-draw bound with literal local shuffles on named cards."""
import sys
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import permutations
from math import factorial, perm
from pathlib import Path

import pytest

from experiments.human_shuffle.actions import PlanError, apply_action, initial_layout
from dev.human_shuffle_planner.check_recursive_pools import guarantees
from experiments.human_shuffle.draws import (
    Pool, balanced_pool, choose_balanced_plan, choose_recursive_plan, draw_counts,
    main, plan_draws, pool_chi2, recursive_pool, uniform_pool_tv,
)
from experiments.human_shuffle.pool_bounds import pocket_passes, queried_pass_bound
from experiments.human_shuffle.probability import independent_chi2
from experiments.human_shuffle.profile import load_profile
from experiments.human_shuffle.tv import forward_noise

PROFILES = Path(__file__).resolve().parents[1] / "examples" / "profiles"
REF = load_profile(PROFILES / "reference_constant_time.json")


def literal_distances(plan, uniform):
    """Execute the printed script, using either all local orders or binary words."""
    n = plan.execution.n
    law = {initial_layout(n): F(1)}
    for step in plan.execution.steps:
        action = step.action
        if action.kind != "riffle":
            new = Counter()
            for piles, mass in law.items():
                new[apply_action(REF, piles, action, n)[0]] += mass
            law = new
            continue
        pos, r = action.args
        size = len(step.layout_before[pos])
        orders = ([(p, F(1, factorial(size))) for p in permutations(range(size))]
                  if uniform else forward_noise(size))
        for _ in range(1 if uniform else r):
            new = Counter()
            for piles, mass in law.items():
                for order, weight in orders:
                    pile = tuple(piles[pos][j] for j in order)
                    new[piles[:pos] + (pile,) + piles[pos+1:]] += weight * mass
            law = new
    draws = Counter()
    for (deck,), mass in law.items():
        draws[deck[:plan.draws]] += mass
    assert sum(draws.values()) == 1
    fair = F(1, perm(n, plan.draws))
    return (sum(max(p - fair, 0) for p in draws.values()),
            sum(p*p / fair for p in draws.values()) - 1)


@pytest.mark.parametrize("pool", [
    Pool(((2, 1), (3, 2))),
    Pool(((3, 1), (3, 1))),
    Pool(((2, 1), (2, 1), (2, 1))),
    Pool(((Pool(((2, 1), (2, 1))), 1), (2, 1))),
    Pool(((Pool(((2, 1), (2, 1))), 2), (2, 1))),
])
def test_exact_named_draws(pool):
    for k in range(1, sum(take for _, take in pool.packets) + 1):
        plan = plan_draws(REF, pool, k, F(9, 10))
        tv, chi2 = literal_distances(plan, True)
        assert tv == plan.uniform_pool_tv
        assert chi2 == pool_chi2(pool, k)
        assert literal_distances(plan, False)[0] <= plan.tv_upper <= F(9, 10)
        bounded = plan_draws(REF, pool, k, F(1), by_moment=True)
        assert literal_distances(bounded, False)[0] <= bounded.tv_upper <= 1


def test_pooling_twice():
    simple = balanced_pool(500, 50)
    assert uniform_pool_tv(simple, 1) == 0
    assert F("0.1004") < uniform_pool_tv(simple, 7) < F("0.1005")
    with pytest.raises(PlanError, match="no room"):
        plan_draws(REF, simple, 7, F(1, 10))
    double = balanced_pool(500, 50, groups=2)
    plan = plan_draws(REF, double, 7, F(1, 10))
    assert F("0.0540") < plan.uniform_pool_tv < F("0.0541")
    assert plan.tv_upper < F("0.09949")
    assert plan.passes_per_pile == 12
    run = plan.execution
    assert len(run.stochastic_indices) == 13
    assert plan.lower_seconds == 98
    assert run.total_seconds == sum(run.breakdown(REF).values()) == 561
    assert run.breakdown(REF)["riffle"] == 468
    assert run.final_layout[0][:50] == tuple(
        group + pile * 50 + i for group in (0, 250)
        for pile, count in enumerate((10, 10, 5)) for i in range(count))


def test_profiles_and_constraints():
    simple = balanced_pool(500, 50)
    for profile, cost in [("reference_constant_time", 415), ("slow_riffles", 965),
                          ("slow_handling", 645)]:
        p = load_profile(PROFILES / f"{profile}.json")
        plan = plan_draws(p, simple, 10, F(1, 3))
        assert plan.execution.total_seconds == cost
        assert plan.tv_upper < F("0.3291")
    sized = load_profile(PROFILES / "size_dependent_example.json")
    uneven = plan_draws(sized, balanced_pool(503, 47), 7, F(1, 3))
    assert uneven.execution.total_seconds == F(136721, 150)
    assert uneven.lower_seconds is None
    assert uneven.tv_upper < F("0.28646")
    with pytest.raises(PlanError, match="capacity"):
        plan_draws(sized, simple, 10, F(1, 3))
    with pytest.raises(PlanError, match="piles"):
        plan_draws(replace(REF, max_storage_piles=4), simple, 10, F(1, 3))
    with pytest.raises(ValueError, match="draws"):
        uniform_pool_tv(simple, 51)
    with pytest.raises(ValueError, match="packet"):
        Pool(((2, 2), (2, 1)))
    with pytest.raises(ValueError, match="groups"):
        balanced_pool(500, 50, 3)


def test_balanced_search_prices_only_certified_groups():
    for n, k, eps, groups, seconds in [(500, 7, F(1, 10), 2, 561),
                                       (500, 10, F(1, 3), 1, 415),
                                       (1000, 7, F(1, 10), 2, 1149)]:
        selected, plan = choose_balanced_plan(REF, n, k, eps)
        assert (selected, plan.execution.total_seconds) == (groups, seconds)
        assert plan.tv_upper <= eps
    with pytest.raises(PlanError, match="no balanced pool"):
        choose_balanced_plan(REF, 500, 7, F(1, 1000))


def test_cli_evidence_and_scope(monkeypatch, capsys):
    args = ["draws", "--profile", str(PROFILES / "reference_constant_time.json"),
            "--n", "500", "--draws", "7", "--epsilon", "1/10"]
    monkeypatch.setattr(sys, "argv", args)
    with pytest.raises(SystemExit) as error:
        main()
    assert error.value.code == 2
    monkeypatch.setattr(sys, "argv", args + ["--unproved", "--steps"])
    main()
    out = capsys.readouterr().out
    assert "First 7 draws in order ONLY" in out and "outside Lean" in out
    assert "Groups: 2" in out and "561 s" in out and "0.099486" in out
    assert "Cut pile" in out and "Riffle pile" in out


def test_draw_counts():
    assert draw_counts(500, 50, 7, F(1, 10)) == (10, 17)
    assert draw_counts(500, 50, 100, F(1, 10)) == (18, 17)
    # A single card in a hand of two can reach exactly half of four places.
    assert draw_counts(4, 2, 1, F(1, 2)) == (1, 1)
    assert draw_counts(4, 2, 1, F(499, 1000)) == (2, 2)
    assert draw_counts(4, 2, 2, F(11, 12)) == (0, 0)


def test_recursive_certificate():
    limits = list(guarantees())
    assert [(d, v) for d, v, _ in limits] == [(7, F(255651, 250000)), (25, F(1321547, 1000000))]
    assert limits[0][2] < F("0.099153")
    assert limits[1][2] < F("0.328978")
    for n in (25, 50, 51, 52, 53, 54, 100, 101, 503, 1001, 6400, 6401):
        root = recursive_pool(n, 50)
        for d, v, _ in limits:
            assert 1 + pool_chi2(root, d) <= v
    for levels, passes in [(8, 14), (32, 15), (128, 16)]:
        n = 50 * 2**(levels-1)
        assert pocket_passes(n) == passes
        assert pocket_passes(n+1) == passes+1


def test_query_budget():
    levels = ((4,), (4, 3), (2, 4, 3, 3))
    r, upper = queried_pass_bound(levels, 2, F(0), F(1, 10))
    # At depth two only the largest two of four factors are charged.
    assert independent_chi2((4, 4, 3, 4, 3), r) <= 4 * upper**2
    assert 4 * upper**2 < independent_chi2((4, 4, 3, 2, 4, 3, 3), r)


def test_recursive_plans():
    for k, target, expected, bound in [
        (7, F(1, 10), (10, 14, 2353, 419), F("0.095024")),
        (25, F(1, 3), (5, 13, 2556, 380), F("0.309811")),
    ]:
        width, plan = choose_recursive_plan(REF, 2000, k, target)
        run = plan.execution
        assert (width, plan.passes_per_pile, run.total_seconds, plan.lower_seconds) == expected
        assert plan.tv_upper <= bound <= target
        assert run.total_seconds == sum(run.breakdown(REF).values())
        plain = plan_draws(REF, recursive_pool(2000, 50), k, target, by_moment=True)
        assert plain.execution.total_seconds == 5772
    with pytest.raises(PlanError, match="no recursive pool"):
        choose_recursive_plan(replace(REF, max_storage_piles=2), 1001, 7, F(1, 10))
    with pytest.raises(ValueError, match="width"):
        recursive_pool(500, 50, 51)


def test_recursive_cli(monkeypatch, capsys):
    args = ["draws", "--profile", str(PROFILES / "reference_constant_time.json"),
            "--unproved", "--n", "500", "--draws", "25", "--epsilon", "1/3", "--recursive"]
    monkeypatch.setattr(sys, "argv", args)
    main()
    out = capsys.readouterr().out
    assert "Recursive width: 5" in out and "600 s" in out and "0.318319" in out
    assert "riffle 507" in out and "outside Lean" in out
    monkeypatch.setattr(sys, "argv", args + ["2", "--steps"])
    main()
    out = capsys.readouterr().out
    assert "Recursive width: 2" in out and "Cut pile" in out


if __name__ == "__main__":
    raise SystemExit(pytest.main([__file__, "-q"]))
