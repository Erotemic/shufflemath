"""A1: the Lean-proved deterministic 99-card protocol as a planner family,
plus the riffle-convention bridge that transfers its TV certificate to the
planner's forward-GSR production semantics.

Pieces:

1. Action structure of the certified 99-card protocols: the 187-riffle
   ``deterministic99_exchange_actions`` (12 actions, 95 + 92 passes, 3
   ``route_fixed`` block swaps, 1 initial cut — mirroring
   ``deterministic99MinimalList``) and the cheaper 148-riffle family
   ``deterministic99_family148_actions`` (12 actions, four identical
   (19, 18) phases = 76 + 72 passes — mirroring
   ``deterministic99Family148List``, the planner's incumbent).
2. Interpreter verification: 590 s for the 187-riffle protocol and 473 s
   for the family protocol at the reference profile
   (148*3 + 1*2 + 3*10), final layout (50, 49).
3. ``route_fixed`` <-> ``twoPileSwap`` alignment: the deterministic
   repartition equals the flat-deck block swap ``[m-k,m) <-> [m,m+k)``
   on random within-pile orders.
4. Gating: the family is offered only at ``n == 99``, ideal model,
   ``eps >= 1/1000``, riffle capacity >= 50.
5. Planner integration: the family candidate is merged into ``plan()``
   and wins the incumbent (the slow general routing family is stubbed so
   the unit test stays fast; the full N=99 planner run is a ledger-level
   check, not a unit test).
6. Convention bridge — the mathematical core of the transfer:

   a. Pointwise, for every word ``w`` and every pile size ``s <= 8``,
      the planner's forward GSR position permutation equals the INVERSE
      of the stable-sort position permutation (the Lean
      ``physicalPileKernel`` / ``BinaryStableSort.pullLaw`` convention):
      ``perm_A(w) = sigma(w)^-1``.  This is a combinatorial identity for
      all ``s``; the test confirms it at every word.
   b. Aggregated: the production ``tv.forward_noise`` law equals the
      inversion pushforward of the stable-sort law, ``s <= 8``.
   c. Plan level, exact rational fixtures at ``n = 8``: for the 99-plan
      shape (palindromic phase pattern) the planner-convention plan law
      is the inversion pushforward of the Lean-convention plan law and
      TV to uniform is equal for both; for asymmetric phase patterns the
      law identity fails but TV equality still holds exactly.  The Lean
      theorem's ``TV < 1/1000`` therefore transfers to the planner's
      plan law from EVERY start deck.  Full machine-check of the bridge
      in Lean is campaign item A4.
"""
import os
import random
import sys
import unittest
from collections import Counter
from dataclasses import replace
from fractions import Fraction as F
from itertools import product
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import routing as RT
from experiments.human_shuffle import tv as TVM
from experiments.human_shuffle.actions import (
    Action, apply_action, interpret,
)
from experiments.human_shuffle.profile import load_profile

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
N = RT.DETERMINISTIC99_N        # 99
M = RT.DETERMINISTIC99_SPLIT[0]  # 50
K = RT.DETERMINISTIC99_EXCHANGE_K  # 25


# ---------------------------------------------------------------------------
# Convention helpers (independent re-implementations of the two riffle
# conventions; the aggregated test below ties them to production code)
# ---------------------------------------------------------------------------

def _word_perm(word):
    """Forward GSR position permutation of one word (tv.forward_noise scan)."""
    cut = word.count(0)
    left, right = 0, cut
    out = []
    for x in word:
        if x == 0:
            out.append(left)
            left += 1
        else:
            out.append(right)
            right += 1
    return tuple(out)


def _stable_sigma(word):
    """Stable-sort new->old position map (Lean physicalPileKernel law):
    ``sigma(j)`` = old position of the ``j``-th card in the deck stable
    sorted by the iid binary labels ``word``."""
    return tuple([i for i in range(len(word)) if word[i] == 0]
                 + [i for i in range(len(word)) if word[i] == 1])


def _inv(perm):
    out = [0] * len(perm)
    for i, v in enumerate(perm):
        out[v] = i
    return tuple(out)


def _pull_perms(s):
    """All forward-GSR position permutations of a pile of size ``s``."""
    return [_word_perm(w) for w in product((0, 1), repeat=s)]


def _stable_perms(s):
    """All stable-sort position permutations of a pile of size ``s``."""
    return [_stable_sigma(w) for w in product((0, 1), repeat=s)]


def _embed(perm, start, n):
    full = list(range(n))
    for j in range(len(perm)):
        full[start + j] = start + perm[j]
    return tuple(full)


def _apply_perm(deck, perm):
    return tuple(deck[perm[j]] for j in range(len(deck)))


def _two_pile_swap(n, m, k):
    """Flat-deck block swap [m-k,m) <-> [m,m+k) as a position permutation
    (the Lean ``twoPileSwap`` / ``fixedCutDeck`` rearrangement)."""
    p = list(range(n))
    for i in range(k):
        p[m - k + i], p[m + i] = p[m + i], p[m - k + i]
    return tuple(p)


def _run_plan(n, m, phases, k, perms_for):
    """Exact plan-law simulation: per phase, ``r0`` passes on pile 0 and
    ``r1`` on pile 1, block swap after every phase except the last (the
    99-plan shape).  Global state aggregation over exact rationals."""
    sw = _two_pile_swap(n, m, k)
    P0 = [_embed(p, 0, n) for p in perms_for(m)]
    P1 = [_embed(p, m, n) for p in perms_for(n - m)]
    states = {tuple(range(n)): F(1)}
    for pi, (r0, r1) in enumerate(phases):
        for _ in range(r0):
            new = Counter()
            for d_, m_ in states.items():
                for s in P0:
                    new[_apply_perm(d_, s)] += m_ / len(P0)
            states = dict(new)
        for _ in range(r1):
            new = Counter()
            for d_, m_ in states.items():
                for s in P1:
                    new[_apply_perm(d_, s)] += m_ / len(P1)
            states = dict(new)
        if pi < len(phases) - 1:
            new = Counter()
            for d_, m_ in states.items():
                new[_apply_perm(d_, sw)] += m_
            states = dict(new)
    return dict(states)


def _tv(law, n):
    u = F(1, factorial(n))
    total = sum((abs(v - u) for v in law.values()), F(0))
    total += (factorial(n) - len(law)) * u
    return total / 2


class TestDeterministic99Actions(unittest.TestCase):
    def setUp(self):
        self.profile = load_profile(
            os.path.join(REPO, "examples", "profiles",
                         "reference_constant_time.json"))
        self.actions = RT.deterministic99_exchange_actions()
        self.family_actions = RT.deterministic99_family148_actions()

    def test_action_structure(self):
        # 1 cut + 3 phases x (2 riffles + 1 route) + 2 final riffles = 12
        self.assertEqual(len(self.actions), 12)
        self.assertEqual(self.actions[0], Action("cut", (0, M)))
        cuts = [a for a in self.actions if a.kind == "cut"]
        riffles = [a for a in self.actions if a.kind == "riffle"]
        routes = [a for a in self.actions if a.kind == "route_fixed"]
        self.assertEqual((len(cuts), len(riffles), len(routes)), (1, 8, 3))
        p0 = sum(a.args[1] for a in riffles if a.args[0] == 0)
        p1 = sum(a.args[1] for a in riffles if a.args[0] == 1)
        self.assertEqual((p0, p1), (95, 92))   # minimalPhaseCounts x3 + final
        self.assertEqual(p0 + p1, 187)
        # phase pattern (24,23) x3 then (23,23); swap table constant
        self.assertEqual([a.args for a in riffles[:2]], [(0, 24), (1, 23)])
        self.assertEqual(riffles[-2].args, (0, 23))
        self.assertEqual(riffles[-1].args, (1, 23))
        table = ((M - K, K), (K, N - M - K))  # ((25, 25), (25, 24))
        self.assertTrue(all(a.args == (table,) for a in routes))
        # swaps sit between phases only (after riffle pairs 2, 5, 8)
        kinds = [a.kind for a in self.actions]
        self.assertEqual(kinds, ["cut", "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle"])

    def test_interpreter_cost_and_layout(self):
        ex = interpret(self.profile, self.actions, N, model="ideal",
                       expect_final_single_pile=False)
        # 187 riffles * 3 s + 1 cut * 2 s + 3 routes * 9 s = 590 s
        self.assertEqual(ex.total_seconds, F(590))
        self.assertEqual([len(p) for p in ex.final_layout], [50, 49])

    def test_family148_action_structure(self):
        fam = self.family_actions
        # 1 cut + 4 phases x (2 riffles) + 3 inter-phase routes = 12
        self.assertEqual(len(fam), 12)
        self.assertEqual(fam[0], Action("cut", (0, M)))
        cuts = [a for a in fam if a.kind == "cut"]
        riffles = [a for a in fam if a.kind == "riffle"]
        routes = [a for a in fam if a.kind == "route_fixed"]
        self.assertEqual((len(cuts), len(riffles), len(routes)), (1, 8, 3))
        p0 = sum(a.args[1] for a in riffles if a.args[0] == 0)
        p1 = sum(a.args[1] for a in riffles if a.args[0] == 1)
        self.assertEqual((p0, p1), (76, 72))   # 4 x (19, 18)
        self.assertEqual(p0 + p1, 148)
        # four identical phases (19, 18); swap table constant
        self.assertEqual([a.args for a in riffles], [(0, 19), (1, 18)] * 4)
        table = ((M - K, K), (K, N - M - K))  # ((25, 25), (25, 24))
        self.assertTrue(all(a.args == (table,) for a in routes))
        # swaps sit between the four phases only (after riffle pairs 2, 4, 6)
        kinds = [a.kind for a in fam]
        self.assertEqual(kinds, ["cut", "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle", "route_fixed",
                                 "riffle", "riffle"])

    def test_family148_interpreter_cost_and_layout(self):
        ex = interpret(self.profile, self.family_actions, N, model="ideal",
                       expect_final_single_pile=False)
        # 148 riffles * 3 s + 1 cut * 2 s + 3 routes * 9 s = 473 s
        self.assertEqual(ex.total_seconds, F(473))
        self.assertEqual([len(p) for p in ex.final_layout], [50, 49])

    def test_initial_cut_is_the_split(self):
        ex = interpret(self.profile, (Action("cut", (0, M)),), N,
                       model="ideal", expect_final_single_pile=False)
        self.assertEqual(ex.final_layout,
                         (tuple(range(M)), tuple(range(M, N))))
        self.assertEqual(ex.total_seconds, F(2))

    def test_route_fixed_is_two_pile_swap(self):
        """route_fixed content rearrangement = flat block swap on the
        (m, N-m) layout, for ANY within-pile order."""
        rng = random.Random(20261218)
        table = ((M - K, K), (K, N - M - K))
        for _ in range(50):
            deck = list(range(N))
            rng.shuffle(deck)
            layout = (tuple(deck[:M]), tuple(deck[M:]))
            new_layout, cost = apply_action(
                self.profile, layout, Action("route_fixed", (table,)), N)
            self.assertEqual(cost, F(9))  # 2 cuts + 2 stacks + 1 move
            flat = tuple(c for pile in new_layout for c in pile)
            expected = (tuple(deck[:M - K]) + tuple(deck[M:M + K])
                        + tuple(deck[M - K:M]) + tuple(deck[M + K:]))
            self.assertEqual(flat, expected)

    def test_gating(self):
        prof = self.profile
        self.assertIsNone(RT.plan_deterministic_exchange(prof, 98, F(1, 1000)))
        self.assertIsNone(RT.plan_deterministic_exchange(prof, 100, F(1, 1000)))
        self.assertIsNone(RT.plan_deterministic_exchange(prof, N, F(1, 1001)))
        res = RT.plan_deterministic_exchange(prof, N, F(1, 1000))
        self.assertIsNotNone(res)
        # the planner presents the cheaper 148-riffle family protocol
        self.assertEqual(res[0], F(473))
        # tv_upper is the EXACT certified scalar q3 + 4*(d50(19)+d49(18))
        # ~ 9.4015e-4, not the rounded 1/1000 gating threshold
        self.assertEqual(res[1], RT.deterministic99_certified_tv())
        self.assertLess(res[1], F(1, 1000))
        self.assertEqual(res[2], RT.deterministic99_family148_actions())
        # eps = 1/100 >= 1/1000: the plan still certifies (TV < 1/1000)
        res2 = RT.plan_deterministic_exchange(prof, N, F(1, 100))
        self.assertIsNotNone(res2)
        self.assertEqual(res2[0], F(473))
        # riffle capacity below the 50-pile: not offered
        lowcap = replace(prof, max_riffle_cards=49)
        self.assertIsNone(
            RT.plan_deterministic_exchange(lowcap, N, F(1, 1000)))
        # non-ideal model: the theorem is an ideal-model statement
        self.assertIsNone(RT.plan_deterministic_exchange(
            prof, N, F(1, 1000), model="randomized_counts"))

    def test_planner_merge(self):
        """The deterministic-99 family candidate is merged into plan() and
        wins the incumbent at N=99 (routing family, the general two-pile
        family, the two-sided family, full piles and Lean's catalogue stubbed;
        those are tested in test_two_pile_family_planner.py, test_full_piles.py,
        test_planner_merge_two_sided and test_proved_plans.py)."""
        from experiments.human_shuffle import planner as PL
        orig = RT.plan_deterministic_routing
        orig_tpf = RT.plan_two_pile_family
        orig_two = PL.plan_two_sided
        orig_proved = PL.proved_plan
        orig_full = PL.plan_full_piles
        RT.plan_deterministic_routing = lambda *a, **k: None
        RT.plan_two_pile_family = lambda *a, **k: None
        PL.plan_two_sided = lambda *a, **k: None
        PL.proved_plan = lambda *a, **k: None
        PL.plan_full_piles = lambda *a, **k: None
        try:
            r = PL.plan(self.profile, N, F(1, 1000), r_max=2)
            r2 = PL.plan(self.profile, N, F(1, 100), r_max=2)
        finally:
            RT.plan_deterministic_routing = orig
            RT.plan_two_pile_family = orig_tpf
            PL.plan_two_sided = orig_two
            PL.proved_plan = orig_proved
            PL.plan_full_piles = orig_full
        self.assertEqual(r.status, "BOUNDED")
        self.assertEqual(r.incumbent_seconds, F(473))
        self.assertEqual(r.lower_bound_seconds, F(59))  # five cuts, surviving pairs
        self.assertEqual(r.tv_upper, RT.deterministic99_certified_tv())
        self.assertEqual(len(r.actions), 12)
        self.assertEqual(r.gap, F(414))
        self.assertEqual(r2.incumbent_seconds, F(473))
        self.assertEqual(r2.tv_upper, RT.deterministic99_certified_tv())

    def test_planner_merge_two_sided(self):
        """The two-sided residual family is merged into plan() and
        wins the incumbent at N=99, eps=1/100 (routing, two-pile and the
        deterministic-99 exchange family stubbed so this candidate
        is the only survivor; its own search defaults are independent of
        --r-max).  Pins the merge win and that the certificate note is
        attached.  The bound itself is validated in
        test_two_sided_residual.py."""
        from experiments.human_shuffle import planner as PL
        orig = RT.plan_deterministic_routing
        orig_tpf = RT.plan_two_pile_family
        orig_dex = RT.plan_deterministic_exchange
        orig_full = PL.plan_full_piles
        PL.plan_full_piles = lambda *a, **k: None
        RT.plan_deterministic_routing = lambda *a, **k: None
        RT.plan_two_pile_family = lambda *a, **k: None
        RT.plan_deterministic_exchange = lambda *a, **k: None
        try:
            r2 = PL.plan(self.profile, N, F(1, 100), r_max=2)
        finally:
            RT.plan_deterministic_routing = orig
            RT.plan_two_pile_family = orig_tpf
            RT.plan_deterministic_exchange = orig_dex
            PL.plan_full_piles = orig_full
        self.assertEqual(r2.status, "BOUNDED")
        self.assertEqual(r2.incumbent_seconds, F(214))
        self.assertLess(r2.tv_upper, F(1, 100))
        self.assertTrue(any("two-sided" in note for note in r2.notes),
                        msg=f"notes: {r2.notes}")


class TestRiffleConventionBridge(unittest.TestCase):
    """The planner/Lean riffle conventions are word-wise inverses; the
    TV-to-uniform of any palindromic plan is convention-independent."""

    def test_pointwise_convention_bridge(self):
        # perm_A(w) = sigma(w)^-1 for every word, every pile size <= 8
        for s in range(1, 9):
            for w in product((0, 1), repeat=s):
                self.assertEqual(_word_perm(w), _inv(_stable_sigma(w)),
                                 msg=f"s={s} w={w}")

    def test_aggregated_law_bridge_production(self):
        # production tv.forward_noise law = inversion pushforward of the
        # stable-sort law (ties the helper to the planner's own code)
        for s in range(1, 9):
            lawA = dict(TVM.forward_noise(s))
            cnt = Counter()
            for w in product((0, 1), repeat=s):
                cnt[_inv(_stable_sigma(w))] += 1
            lawB = {p: F(v, 2 ** s) for p, v in cnt.items()}
            self.assertEqual(lawA, lawB, msg=f"s={s}")

    def test_plan_law_fixtures(self):
        """Exact plan-level fixtures at n = 8.  Palindromic phase patterns
        (the 99-plan shape) satisfy law_P = inv#law_L; asymmetric patterns
        break the law identity but keep TV equality exactly — the TV
        statement is the robust invariant the Lean certificate transfers
        through."""
        fixtures = (
            # (phases, exact TV to uniform, law identity holds?)
            (((2, 2), (2, 2)), F(93386219491, 169114337280), True),
            (((2, 1), (1, 2)), F(304976411, 440401920), False),
            (((3, 2), (2, 3)), F(468718426411, 901943132160), False),
            (((2, 2),), F(4069825, 4128768), True),
            # the 148-riffle family shape: four identical palindromic phases
            (((1, 2), (1, 2), (1, 2), (1, 2)),
             F(1002966934088003, 5541538603991040), True),
        )
        n, m, k = 8, 4, 2
        for phases, tv_exact, law_id in fixtures:
            with self.subTest(phases=phases):
                lawP = _run_plan(n, m, phases, k, _pull_perms)
                lawL = _run_plan(n, m, phases, k, _stable_perms)
                invL = {_inv(x): v for x, v in lawL.items()}
                self.assertEqual(_tv(lawP, n), tv_exact)
                self.assertEqual(_tv(lawL, n), tv_exact)
                self.assertEqual(lawP == invL, law_id)


if __name__ == "__main__":
    unittest.main()