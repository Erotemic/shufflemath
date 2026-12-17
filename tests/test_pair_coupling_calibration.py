"""Regression: the pair-coupling calibration tool must agree with
from-scratch GSR word enumeration, literal routing, and the committed
exact-TV reference propagator.

``dev/human_shuffle_planner/calibrate_pair_coupling.py`` computes the
exact finite-kernel survival DP of the scaffold's §D2 coupled pair.  Its
correctness rests on three conventions that are easy to get silently
wrong, and these tests pin each one against independent code:

* the residual kernels are CARD-MAP kernels of ``R = (Q - alpha*H)/(1-alpha)``
  (the batch law is NOT inverse-symmetric, so reading them off ``sigma``
  instead of ``sigma^{-1}`` evolves the pair with the wrong dynamics);
* ``route_perm`` must mirror the protocol's fixed-table route exactly;
* the coupling chain ``exact_TV(t) <= (n-1) * s_max(t)`` (D1: coupling
  inequality for one transposition, triangle inequality over the
  ``<= n-1`` transposition decomposition, averaging against the
  stationary uniform) must hold against literal exact TV.

The GSR enumeration below shares no code with the tool or with
``experiments.human_shuffle.tv``: its own word semantics, its own
composition order, its own mass bookkeeping.
"""
import importlib.util
import os
import sys
import unittest
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

from experiments.human_shuffle import routing as R  # noqa: E402

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_tool():
    spec = importlib.util.spec_from_file_location(
        "hsp_calibrate_pair_coupling",
        os.path.join(REPO, "dev", "human_shuffle_planner",
                     "calibrate_pair_coupling.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


TOOL = load_tool()


def load_measure_tool():
    spec = importlib.util.spec_from_file_location(
        "hsp_measure_overlap_tv_ref",
        os.path.join(REPO, "dev", "human_shuffle_planner",
                     "measure_overlap_tv.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


MEASURE = load_measure_tool()


def _scratch_single_pass(s):
    """One forward GSR pass as {perm: mass}: new[i] = old[perm[i]].

    cut = number of 0 symbols; the left source half is the bottom `cut`
    slots; each word symbol consumes the next slot of its half.
    """
    words = list(product((0, 1), repeat=s))
    cnt = Counter()
    for w in words:
        cut = w.count(0)
        left, right = 0, cut
        perm = []
        for x in w:
            if x == 0:
                perm.append(left)
                left += 1
            else:
                perm.append(right)
                right += 1
        cnt[tuple(perm)] += 1
    return {p: F(c, len(words)) for p, c in cnt.items()}


def _scratch_batch_law(s, r):
    """Law of r sequential passes: sigma = pi_1 o pi_2 o ... o pi_r.

    The FIRST pass is applied to the deck, so it is the outermost
    function of the composition.
    """
    single = _scratch_single_pass(s)
    law = dict(single)
    for _ in range(r - 1):
        new = {}
        for pi1, m1 in law.items():
            for pi2, m2 in single.items():
                comp = tuple(pi1[pi2[i]] for i in range(s))
                new[comp] = new.get(comp, F(0)) + m1 * m2
        law = new
    return law


def _scratch_kernels(s, r):
    """Independent (alpha, K1, K2) from literal word enumeration.

    alpha = (a)_s / a^s with a = 2^r; K1/K2 are the CARD-MAP residual
    kernels: K1[u][v] = P_R(card at u moves to v) = P_R(sigma(v) = u),
    K2[(u,v)][a*s+b] = P_R(sigma^{-1}(u)=a, sigma^{-1}(v)=b).
    """
    Q = _scratch_batch_law(s, r)
    assert sum(Q.values()) == 1
    a = 2 ** r
    num = 1
    for i in range(s):
        num *= a - i
    alpha = F(num, a ** s)
    denom = 1 - alpha
    single = [[F(0)] * s for _ in range(s)]
    pair = {(u, v): Counter() for u in range(s) for v in range(u + 1, s)}
    for perm, m in Q.items():
        pinv = [0] * s
        for i, j in enumerate(perm):
            pinv[j] = i
        for u in range(s):
            single[u][pinv[u]] += m
        for u in range(s):
            for v in range(u + 1, s):
                pair[(u, v)][pinv[u] * s + pinv[v]] += m
    K1 = [[(single[u][v] - alpha / s) / denom for v in range(s)]
          for u in range(s)]
    K2 = {}
    for (u, v), row in pair.items():
        flat = [F(0)] * (s * s)
        for ab, m in row.items():
            aa, bb = divmod(ab, s)
            if aa != bb:
                flat[ab] = (m - alpha / (s * (s - 1))) / denom
        K2[(u, v)] = flat
    return alpha, K1, K2


def _scratch_route_map(n, sizes, table):
    """Slot map T[old] = new of the protocol's fixed-table route."""
    p = len(sizes)
    spans = []
    st = 0
    for s in sizes:
        spans.append((st, st + s))
        st += s
    deck = tuple(range(n))
    new = []
    for j in range(p):
        for i in range(p):
            lo, _ = spans[i]
            off = sum(table[i][jj] for jj in range(j))
            new.extend(deck[lo + off:lo + off + table[i][j]])
    T = [0] * n
    for pos, old in enumerate(new):
        T[old] = pos
    return T


class TestKernelSemantics(unittest.TestCase):
    def test_kernels_match_scratch_enumeration(self):
        for s, r in [(3, 2), (4, 2), (3, 3), (4, 3)]:
            with self.subTest(s=s, r=r):
                alpha, K1, K2 = TOOL.residual_pair_kernels(s, r)
                s_alpha, s_K1, s_K2 = _scratch_kernels(s, r)
                self.assertEqual(alpha, s_alpha)
                self.assertEqual(K1, s_K1)
                self.assertEqual(K2, s_K2)

    def test_batch_law_not_inverse_symmetric_at_s4(self):
        # The card-map convention matters: Q is NOT inverse-symmetric at
        # s=4, so a sigma-read kernel would give a different (wrong) DP.
        Q = TOOL.batch_law(4, 3)
        perm = (2, 0, 3, 1)
        self.assertIn(perm, Q)
        pinv = [0] * 4
        for i, j in enumerate(perm):
            pinv[j] = i
        self.assertNotEqual(Q[perm], Q.get(tuple(pinv), F(0)))


class TestRouteSemantics(unittest.TestCase):
    def test_route_perm_matches_protocol_route(self):
        for sizes in [(2, 2), (3, 3), (2, 2, 2), (4, 4), (5, 5)]:
            with self.subTest(sizes=sizes):
                n = sum(sizes)
                table = R.balanced_overlap(sizes)
                self.assertEqual(TOOL.route_perm(n, sizes, table),
                                 _scratch_route_map(n, sizes, table))

    def test_route_perm_is_a_permutation(self):
        for sizes in [(3, 3), (2, 2, 2), (5, 5)]:
            n = sum(sizes)
            table = R.balanced_overlap(sizes)
            T = TOOL.route_perm(n, sizes, table)
            self.assertEqual(sorted(T), list(range(n)))


class TestIncrementalTvMatchesReference(unittest.TestCase):
    def test_trajectory_equals_from_scratch_protocol_calls(self):
        # protocol_exact_tv is itself brute-force-verified by
        # tests/test_overlap_tv_measurement.py; exact equality of the
        # incremental trajectory with it pins the refactored propagator.
        for n, sizes, r, T in [(4, (2, 2), 1, 3), (6, (3, 3), 1, 3)]:
            with self.subTest(n=n, r=r):
                table = R.balanced_overlap(sizes)
                traj = TOOL.exact_tv_trajectory(n, sizes, table, r, T,
                                                support_cap=10 ** 6)
                for t in range(T + 1):
                    ref = MEASURE.protocol_exact_tv(n, sizes, table, r, t,
                                                    10 ** 6)
                    self.assertEqual(traj[t], ref)


class TestCouplingChain(unittest.TestCase):
    def test_chain_bound_monotonicity_and_formula(self):
        cases = [(4, (2, 2), 1, 3), (6, (3, 3), 2, 2), (8, (4, 4), 3, 3)]
        for n, sizes, r, T in cases:
            with self.subTest(n=n, r=r):
                table = R.balanced_overlap(sizes)
                traj = TOOL.pair_survival_trajectory(n, sizes, table, r, T)
                q = R.finite_macro_q(sizes, r)
                self.assertEqual(traj[0], 1)
                for t in range(1, T + 1):
                    self.assertLessEqual(traj[t], traj[t - 1])
                    self.assertLessEqual(traj[t], (1 - q) ** t)

    def test_exact_tv_le_coupling_bound(self):
        # The D1 chain: exact full-deck TV <= (n-1) * s_max for the D2
        # coupled pair, checked against literal exact propagation.
        cases = [(4, (2, 2), 1, 3), (6, (3, 3), 2, 2), (6, (3, 3), 1, 2)]
        for n, sizes, r, T in cases:
            with self.subTest(n=n, r=r):
                table = R.balanced_overlap(sizes)
                dp = TOOL.pair_survival_trajectory(n, sizes, table, r, T)
                tv = TOOL.exact_tv_trajectory(n, sizes, table, r, T,
                                              support_cap=10 ** 6)
                for t in range(min(len(dp), len(tv))):
                    self.assertLessEqual(tv[t], (n - 1) * dp[t])


class TestAllPairsRate(unittest.TestCase):
    """The chain-free all-pairs rate ``(1-q)^t``: measured support + caveat.

    The DP's all-pairs survival obeys ``s_max <= (1-q)^t`` at every measured
    instance (``TestCouplingChain``).  The further step -- the exact
    full-deck TV bounded directly by ``(1-q)^t``, with NO ``(n-1)`` chain
    factor -- is NOT implied by the neighbor-only event analysis (scaffold
    G1 caveat: neighbor coalescence does not give a global ``1-q``
    coefficient).  Its support is empirical, measured here against literal
    exact propagation:

    * n=4 (2,2) r=1, n=6 (3,3) r=2, n=8 (4,4) r=3: ``tv[t] <= (1-q)^t``
      for EVERY horizon ``t <= T``, with large margin at the certificate
      horizons;
    * negative control: n=6 (2,2,2) r=2 at ``t=1``: ``tv = 41/45 >
      (1-q)^1 = 229/256`` (q = 27/256) -- the rate transiently FAILS while
      the law is still far from uniform (and from ``t=2`` on it holds
      again).  The chained ``(n-1)(1-q)^t`` bound is valid at every one of
      these horizons, which is why it stays the proven fallback.
    """

    def test_all_pairs_rate_holds_at_measured_instances(self):
        cases = [(4, (2, 2), 1, 4), (6, (3, 3), 2, 4), (8, (4, 4), 3, 4)]
        for n, sizes, r, T in cases:
            with self.subTest(n=n, sizes=sizes, r=r):
                table = R.balanced_overlap(sizes)
                q = R.finite_macro_q(sizes, r)
                tv = TOOL.exact_tv_trajectory(n, sizes, table, r, T,
                                              support_cap=10 ** 6)
                for t in range(T + 1):
                    self.assertLessEqual(tv[t], (1 - q) ** t)

    def test_transient_failure_at_small_horizon_is_real(self):
        # Negative control pinning the measured caveat: the all-pairs rate
        # is NOT universally valid; at n=6 (2,2,2) r=2 it fails at t=1
        # (far-from-uniform transient) and holds from t=2 on.
        n, sizes, r, T = 6, (2, 2, 2), 2, 4
        table = R.balanced_overlap(sizes)
        q = R.finite_macro_q(sizes, r)
        tv = TOOL.exact_tv_trajectory(n, sizes, table, r, T,
                                      support_cap=10 ** 6)
        self.assertGreater(tv[1], (1 - q) ** 1)
        for t in range(2, T + 1):
            self.assertLessEqual(tv[t], (1 - q) ** t)


if __name__ == "__main__":
    unittest.main()