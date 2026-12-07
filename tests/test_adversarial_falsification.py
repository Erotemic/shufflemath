"""Adversarial falsification tests for the final acceptance round (task 10).

These tests attack the headline first-mode spectral claims with an
independent exact-rational enumeration of the Bernoulli-Laplace exchange
chain — literal hypergeometric transitions, no reuse of the production
oracle's derivation:

1. The enumerated transition matrix is stochastic and the hypergeometric
   stationary law is invariant.
2. The first-mode contraction identity  E[K^1 f](x) = lambda_1 * f(x)  holds
   exactly for the centered linear mode f(x) = x - m*r/N, with
   lambda_1 = 1 - N*k/(m*(N-m)) as claimed by
   ``experiments.spectral_first_mode.first_mode_factor``.
3. ``worst_case_lower_bound`` is a VALID lower bound: for every tested
   configuration and t, the claimed bound never exceeds the true worst-case
   TV  max_x TV(K^t(x,.), pi)  computed by exact matrix powering.  (The
   December-5 regression was a FALSE lower bound; this test actively hunts
   for violations.)
4. The bound is non-trivial where the macrostate is non-degenerate
   (a < b, t >= 1, lambda_1 != 0).
"""
from __future__ import annotations

import unittest
from fractions import Fraction as F

from experiments.spectral_first_mode import (
    first_mode_factor,
    worst_case_lower_bound,
)


def _choose(n: int, k: int) -> F:
    if k < 0 or k > n:
        return F(0)
    num = F(1)
    for i in range(k):
        num = num * (n - i) / (i + 1)
    return num


def _macro_range(N: int, m: int, r: int) -> tuple[int, int]:
    return max(0, m + r - N), min(m, r)


def _transition_matrix(N: int, m: int, r: int, k: int) -> dict[int, dict[int, F]]:
    """Exact BL exchange chain on macrostates x = #red in left pile.

    Swap k cards from the left pile (m cards, x red) with k cards from the
    right pile (N-m cards, r-x red).  x' = x - i + j with i reds leaving and
    j reds entering; both draws are hypergeometric and independent.
    """
    a, b = _macro_range(N, m, r)
    left_den = _choose(m, k)
    right_den = _choose(N - m, k)
    P: dict[int, dict[int, F]] = {}
    for x in range(a, b + 1):
        row: dict[int, F] = {}
        for i in range(0, min(k, x) + 1):
            for j in range(0, min(k, r - x) + 1):
                p = (_choose(x, i) * _choose(m - x, k - i) / left_den
                     * _choose(r - x, j) * _choose(N - m - (r - x), k - j)
                     / right_den)
                xp = x - i + j
                if a <= xp <= b:
                    row[xp] = row.get(xp, F(0)) + p
        P[x] = row
    return P


def _stationary(N: int, m: int, r: int) -> dict[int, F]:
    """Hypergeometric stationary law: pi(x) = C(m,x) C(N-m,r-x) / C(N,r)."""
    a, b = _macro_range(N, m, r)
    den = _choose(N, r)
    return {x: _choose(m, x) * _choose(N - m, r - x) / den
            for x in range(a, b + 1)}


def _tv(mu: dict[int, F], pi: dict[int, F]) -> F:
    return sum(abs(mu.get(x, F(0)) - pi.get(x, F(0))) for x in pi) / 2


def _row_of(P: dict[int, dict[int, F]], x: int, t: int) -> dict[int, F]:
    """Exact t-step distribution from point mass at x (matrix powering)."""
    cur = {y: (F(1) if y == x else F(0)) for y in P}
    for _ in range(t):
        nxt = {y: F(0) for y in P}
        for z, p in cur.items():
            if p == 0:
                continue
            for y, q in P[z].items():
                nxt[y] += p * q
        cur = nxt
    return cur


class TestAdversarialFalsification(unittest.TestCase):
    CONFIGS = [(6, 3, 3, 1), (8, 4, 4, 2), (6, 2, 2, 1), (10, 5, 5, 3),
               (7, 3, 4, 1), (9, 4, 3, 2)]

    def test_transitions_stochastic_and_stationary_invariant(self):
        for N, m, r, k in self.CONFIGS:
            P = _transition_matrix(N, m, r, k)
            pi = _stationary(N, m, r)
            for x, row in P.items():
                self.assertEqual(sum(row.values()), 1,
                                 f"row {x} not stochastic for {(N, m, r, k)}")
            # pi P = pi
            img = {y: F(0) for y in pi}
            for x, row in P.items():
                for y, p in row.items():
                    img[y] += pi[x] * p
            for y in pi:
                self.assertEqual(img[y], pi[y],
                                 f"stationarity violated at {(N, m, r, k)}, {y}")

    def test_first_mode_identity_exact(self):
        for N, m, r, k in self.CONFIGS:
            P = _transition_matrix(N, m, r, k)
            lam = first_mode_factor(N, m, k)
            mean = F(m * r, N)
            for x in P:
                f = lambda y: F(y) - mean  # noqa: E731
                EK = sum(p * f(y) for y, p in P[x].items())
                self.assertEqual(EK, lam * f(x),
                                 f"first-mode identity violated at {(N, m, r, k)}, {x}")

    def test_worst_case_bound_is_valid_lower_bound(self):
        """Actively hunt for violations: bound > true worst-case TV."""
        for N, m, r, k in self.CONFIGS:
            P = _transition_matrix(N, m, r, k)
            pi = _stationary(N, m, r)
            for t in (1, 2, 3, 5):
                bound = worst_case_lower_bound(N, m, k, t, r=r)
                true_worst = max(
                    _tv(_row_of(P, x, t), pi) for x in P)
                self.assertLessEqual(
                    bound, true_worst,
                    f"FALSE lower bound for (N,m,k,r,t)={(N,m,k,r,t)}: "
                    f"bound={bound} > true_worst={true_worst}")

    def test_bound_nontrivial_where_nondegenerate(self):
        for N, m, r, k in self.CONFIGS:
            a, b = _macro_range(N, m, r)
            lam = first_mode_factor(N, m, k)
            bound = worst_case_lower_bound(N, m, k, 1, r=r)
            if a < b and lam != 0:
                self.assertGreater(bound, 0,
                                   f"bound trivially 0 at {(N, m, r, k)}")
            if a >= b:
                self.assertEqual(bound, 0)


if __name__ == "__main__":
    unittest.main()
