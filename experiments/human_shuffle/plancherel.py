"""Plancherel routing trace certificate: rigorous full-deck TV bound.

Mechanism by Claude Opus 5.6 (2026-12-22); derivation in
``docs/planning/proof-strategies/2026-12-22-plancherel-routing-certificate.md``
and review ``docs/planning/reviews/2026-12-22-progress-review.md``.  Moved
from ``dev/human_shuffle_planner/plancherel_routing_bound.py`` (now a CLI
shim re-exporting this module) so the planner can wire the family in as a
candidate (review step 2).

Protocol: (riffle every pile r times, fixed route) x R, then riffle every
pile r times and stack.  With T_J the J-card Hilbert-Schmidt trace of one
ideal round P (make each pile uniform, then deal by the fixed table m):

    h_k <= (T_J - 1) / C(J,k)                      (any k <= J <= N/2)
    chi2(R) <= sum_{1<=k<=K2} C(N,k) h_k^R  +  sum_{k>K2} d_lam^(1-R) pi(m)^(-R)
    TV <= sqrt(chi2)/2 + (R+1) * sum_i d_{n_i}(r).

The bound holds for EVERY start state because P commutes with relabelling
cards and relabelling is transitive, so chi2(delta_x P^R, U) = ||P^R||_HS^2
- 1 is start-independent.  All TV arithmetic is integer/rational and
rounded UP.  This is a Python certificate, not a Lean proof: the status is
*paper proof plus exact Python certificate*, NOT machine-checked.

    python3 -m experiments.human_shuffle.plancherel --n 500
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path
from typing import Optional, Tuple

from .actions import Action, PlanError, interpret
from .profile import HumanProfile, load_profile
from .routing import (
    _final_stack_actions, _setup_cut_actions, balanced_overlap,
    balanced_sizes_p)
from ..literature_model_checks import single_tv

ROOT = Path(__file__).resolve().parents[2]

BITS = 2400
ONE = 1 << BITS


def up(x: F) -> int:
    """Smallest multiple of 2^-BITS that is >= x, as an integer."""
    return -((-x.numerator << BITS) // x.denominator)


def mul_up(a, b, deg):
    out = [0] * (min(deg, len(a) + len(b) - 2) + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:len(out) - i]):
                out[i + j] += x * y
    return [-((-v) >> BITS) for v in out]


def _row_poly(row, n):
    """sum_r z^r [sum_{|a|=r} prod_j C(m_j,a_j)^2 a_j!] / ((n)_r)^2."""
    poly = [1]
    for m in row:
        w = [comb(m, a) ** 2 * factorial(a) for a in range(m + 1)]
        new = [0] * (len(poly) + m)
        for i, x in enumerate(poly):
            for a, y in enumerate(w):
                new[i + a] += x * y
        poly = new
    return [up(F(v * factorial(n - r) ** 2, factorial(n) ** 2))
            for r, v in enumerate(poly)]


def trace_upper(sizes, table, jmax):
    """[T_0..T_jmax] upper bounds (F), by Cauchy-Schwarz over rows/columns."""
    def side(rows):
        acc, cache = [ONE], {}
        for row, n in zip(rows, sizes):
            key = (tuple(sorted(row)), n)
            if key not in cache:
                cache[key] = _row_poly(row, n)
            acc = mul_up(acc, cache[key], jmax)
        return acc
    a, b = side(table), side(tuple(zip(*table)))
    out = []
    for j in range(jmax + 1):
        x = a[j] if a[j] == b[j] else isqrt(a[j] * b[j]) + 1
        out.append(F(factorial(j) * x, ONE))
    return out


def h1_exact(sizes, table):
    """T_1 - 1; zero iff one card's next pile is exactly proportional."""
    return sum(F(m * m, sizes[i] * sizes[j]) for i, row in enumerate(table)
               for j, m in enumerate(row)) - 1


def h2_exact(sizes, table):
    """T_2 - 2 T_1 + 1 over the labelled two-card chain."""
    p = len(sizes)
    cells = [(i, j, table[i][j]) for i in range(p) for j in range(p)]
    ff = [n * (n - 1) for n in sizes]
    tot = sum(F(m * m, sizes[i] * sizes[j]) for i, j, m in cells)
    rowsum = [sum(F(table[i][j] ** 2, sizes[j]) for j in range(p)) for i in range(p)]
    colsum = [sum(F(table[i][j] ** 2, sizes[i]) for i in range(p)) for j in range(p)]
    # start from the "all different" product formula, then correct shared lines
    t2 = tot * tot
    for i in range(p):                              # same row, any columns
        t2 += rowsum[i] ** 2 * (F(1, ff[i]) - F(1, sizes[i] ** 2))
    for j in range(p):                              # same column, any rows
        t2 += colsum[j] ** 2 * (F(1, ff[j]) - F(1, sizes[j] ** 2))
    for i, j, m in cells:                           # same cell: exact weight
        ni, nj = sizes[i], sizes[j]
        used = F(m ** 4) * (F(1, ni ** 2 * nj ** 2)
                            + F(1, nj ** 2) * (F(1, ff[i]) - F(1, ni ** 2))
                            + F(1, ni ** 2) * (F(1, ff[j]) - F(1, nj ** 2)))
        t2 += F((m * (m - 1)) ** 2, ff[i] * ff[j]) - used
    return t2 - 2 * (1 + h1_exact(sizes, table)) + 1


def h_exact_constant(p, m, kmax):
    """Exact h_0..h_kmax for the constant p x p table m (pile size s = p m).

    log sum_a C(m,a)^2 a! x^a = sum c_n x^n turns the table sum into a sum
    over partitions rho of j:  T_j / j! = sum_rho prod(c_n^{m_n}/m_n!) L(p_rho)^2,
    L the functional t^r -> prod 1/(s)_{r_i}; then invert T_j = sum C(j,k) h_k.
    """
    s = p * m
    w = [F(comb(m, a) ** 2 * factorial(a)) for a in range(m + 1)]
    w += [F(0)] * kmax
    c = [F(0)] * (kmax + 1)
    for n in range(1, kmax + 1):
        c[n] = (n * w[n] - sum(j * c[j] * w[n - j] for j in range(1, n))) / n

    def parts(n, mx):
        if n == 0:
            yield ()
        for a in range(min(n, mx), 0, -1):
            for rest in parts(n - a, a):
                yield (a,) + rest

    def aut(rho):
        out = 1
        for a in set(rho):
            out *= factorial(rho.count(a))
        return out

    phi = [{rho: F(factorial(s - n), factorial(s) * aut(rho))
            for rho in parts(n, n)} if n <= s else {} for n in range(kmax + 1)]

    def mul(x, y):
        out = [{} for _ in range(kmax + 1)]
        for i in range(kmax + 1):
            for j in range(kmax + 1 - i):
                for a, u in x[i].items():
                    for b, v in y[j].items():
                        key = tuple(sorted(a + b, reverse=True))
                        out[i + j][key] = out[i + j].get(key, 0) + u * v
        return out

    acc, base, e = None, phi, p
    while e:
        if e & 1:
            acc = base if acc is None else mul(acc, base)
        e >>= 1
        if e:
            base = mul(base, base)
    t = []
    for n in range(kmax + 1):
        tot = F(0)
        for rho, v in acc[n].items():
            z = F(aut(rho)) * v * v
            for a in rho:
                z *= c[a]
            tot += z
        t.append(tot * factorial(n))
    return [sum((-1) ** (k - j) * comb(k, j) * t[j] for j in range(k + 1))
            for k in range(kmax + 1)]


@lru_cache(maxsize=None)
def _relaxed_worst_prod_factorial(n, p, cap):
    """Max of prod_j (lam_j + p - 1 - j)! over {0 <= lam_j <= cap, sum = n}.

    log(v+c)! is convex in v, so the max is at a vertex of the relaxed
    polytope: rows equal to ``cap`` or 0 except one; larger offsets gain more,
    so they are filled first.  Scan the position of the exceptional row.
    Returns None when p*cap < n (no feasible vertex).
    """
    if p * cap < n:
        return None
    q, rem = divmod(n, cap)
    if rem == 0:
        q, rem = q - 1, cap
    worst = 0
    for i in range(p):
        others = [j for j in range(p) if j != i]
        lam = [0] * p
        for j in others[:q]:
            lam[j] = cap
        lam[i] = rem
        assert sum(lam) == n
        v = 1
        for j in range(p):
            v *= factorial(lam[j] + p - 1 - j)
        worst = max(worst, v)
    return worst


@lru_cache(maxsize=None)
def min_dim_lower(n, p, top):
    """Lower bound on dim S^lam over lam |- n, <= p rows, lam_1 <= top.

    dim = n! prod_{i<j}(l_i-l_j)/prod l_i!, l_i = lam_i+p-i, factors >= 1.
    """
    worst = _relaxed_worst_prod_factorial(n, p, top)
    return None if worst is None else F(factorial(n), worst)


@lru_cache(maxsize=None)
def v_min(p):
    """Lower bound on prod_{i<j}(l_i - l_j) for l_i = lam_i + p - 1 - i.

    l_i - l_j = (lam_i - lam_j) + (j - i) >= j - i since lam is decreasing,
    and for each gap delta in 1..p-1 there are p - delta pairs, so the product
    is at least prod_delta (p - delta)^delta.
    """
    v = 1
    for delta in range(1, p):
        v *= (p - delta) ** delta
    return F(v)


@lru_cache(maxsize=None)
def dim_lower_hook(n, p, k):
    """Lower bound on dim S^lam for every lam |- n with lam_1 = n - k, <= p rows.

    Writing mu for the shape below the first row (mu |- k, mu_1 <= a := n - k,
    at most p - 1 rows) and conj(mu) for its conjugate, the hook formula
    (validated exactly for all N <= 12 against hook-length dimensions) gives

        dim = C(n,k) f^mu prod_{j=1..ell(mu')} (a - j + 1)/(a - j + 1 + mu'_j).

    Three independent lower bounds are combined by taking the max:

    * B1 (2k <= n): each mu'_j <= p - 1, so the penalty product is at least
      C(a,k)/C(a+p-1,k); with f^mu >= 1 this gives C(n,k)C(a,k)/C(a+p-1,k).
    * B2' (3k <= n): penalty >= exp(-sum_j mu'_j/(a-j+1)) >= exp(-k/(a-k+1))
      (sum mu'_j = k, j <= mu_1 <= k), and exp(-x) >= 1 - x gives the rational
      bound C(n,k)(n-3k+1)/(n-2k+1).  This is tight at two-row shapes.
    * B2 (2k > n): mu'_j <= p - 1 for all j <= a gives C(n,k)/C(a+p-1,p-1).
    * polyV: dim >= n! v_min(p) / max prod (lam_j+p-1-j)!, with the polytope
      restricted to lam_1 <= a (valid because lam_1 = a for degree k).

    Returns None when no such lam exists (k > a(p-1)).
    """
    a = n - k
    if k == 0:
        return F(1)                      # lam = (n): trivial representation
    if a < 0 or k > a * (p - 1):
        return None
    bounds = []
    if 2 * k <= n:
        bounds.append(F(comb(n, k) * comb(n - k, k), comb(n + p - 1 - k, k)))
        if n - 3 * k + 1 > 0:
            bounds.append(F(comb(n, k) * (n - 3 * k + 1), n - 2 * k + 1))
    else:
        bounds.append(F(comb(n, k), comb(n - k + p - 1, p - 1)))
    worst = _relaxed_worst_prod_factorial(n, p, a)
    if worst is not None:
        bounds.append(F(factorial(n), worst) * v_min(p))
    return max(bounds)


@lru_cache(maxsize=None)
def min_dim_lower_hook(n, p, top):
    """min over lam |- n, <= p rows, lam_1 <= top of dim_lower_hook(n,p,n-lam_1).

    Valid lower bound on min_dim_lower for the same tail (max with it in chi2
    keeps the certificate sound).  Validated against exact hook-length
    dimensions for all n <= 31, p <= 9, every top, every partition.
    """
    if p * top < n:
        return None
    kmin = max(0, n - top)
    kmax = n * (p - 1) // p
    best = None
    for k in range(kmin, kmax + 1):
        b = dim_lower_hook(n, p, k)
        if b is None:
            continue
        if best is None or b < best:
            best = b
    return best


class RoutingBound:
    def __init__(self, sizes, table=None):
        self.sizes = tuple(sizes)
        self.table = table or balanced_overlap(self.sizes)
        self.n, self.p = sum(self.sizes), len(self.sizes)
        n = self.n
        self.jmax = n // 2
        self.k2 = self.jmax
        self.step = max(1, n // 50)
        T = trace_upper(self.sizes, self.table, self.jmax)
        self.T = T
        self.h = [F(1), h1_exact(self.sizes, self.table),
                  h2_exact(self.sizes, self.table)]
        for k in range(3, self.k2 + 1):
            self.h.append(min((T[j] - 1) / comb(j, k)
                              for j in range(k, self.jmax + 1)))
        cells = {m for row in self.table for m in row}
        if len(cells) == 1:
            ex = h_exact_constant(self.p, cells.pop(), min(12, self.k2))
            self.h[:len(ex)] = ex
        num = 1
        for s in self.sizes:
            num *= factorial(s) ** 2
        den = factorial(n)
        for row in self.table:
            for m in row:
                den *= factorial(m)
        self.inv_pi = F(den, num)      # 1 / P(overlap table = m)

    def chi2(self, R):
        """Upper bound on chi^2 after R routes, best low/high degree split."""
        count = comb(self.n + self.p - 1, self.p - 1)      # >= #partitions
        lo, best = F(0), None
        for k in range(1, self.k2 + 1):
            lo += comb(self.n, k) * self.h[k] ** R
            if k % self.step and k != self.k2:
                continue
            top = self.n - k - 1
            d = min_dim_lower(self.n, self.p, top)
            dh = min_dim_lower_hook(self.n, self.p, top)
            if d is not None and dh is not None:
                d = max(d, dh)      # max of two valid lower bounds is valid
            elif dh is not None:
                d = dh
            hi = 0 if d is None else count * self.inv_pi ** R / d ** (R - 1)
            if best is None or lo + hi < best:
                best = lo + hi
        return best


def sqrt_up(x: F) -> F:
    s = 10 ** 30
    return F(isqrt(x.numerator * s * s // x.denominator) + 1, s)


@lru_cache(maxsize=None)
def d(s, r):
    return single_tv(s, r)


def _mixed_passes(sizes, budget, r_max):
    """Cheapest per-pile pass vector under a residual budget (float DP).

    Minimizes sum_i r_i subject to sum_i d(s_i, r_i) <= budget by exact
    dynamic programming over (pile index, total passes) with value = the
    minimum residual sum.  Greedy water-filling is INVALID here: d(s, r)
    is not convex in r (it sits at 1.0 below the mixing threshold and
    then decays steeply), so marginal gains increase before they decay
    and greedy concentrates passes on one pile instead of equalizing.
    A relative margin absorbs float rounding of the residual sums so the
    caller's exact rational re-verification accepts the returned vector
    whenever a feasible one exists at that total; float noise can only
    cost a candidate, never soundness.  Returns a tuple of per-pile pass
    counts in [1, r_max] with minimum total, or None if nothing fits.
    """
    p = len(sizes)
    if p == 0:
        return None
    t_max = p * r_max
    cur = [[float(d(s, r)) for r in range(r_max + 1)] for s in sizes]
    threshold = budget * (1.0 - 1e-9)
    if threshold <= 0.0:
        return None
    inf = float("inf")
    dp = [inf] * (t_max + 1)
    dp[0] = 0.0
    parents = []
    for i in range(p):
        ndp = [inf] * (t_max + 1)
        par = [0] * (t_max + 1)
        ci = cur[i]
        lo_t, hi_t = i, min(t_max, (i + 1) * r_max)
        for t in range(lo_t, hi_t + 1):
            base = dp[t]
            if base == inf:
                continue
            for r in range(1, r_max + 1):
                nt = t + r
                if nt > t_max:
                    break
                val = base + ci[r]
                if val < ndp[nt]:
                    ndp[nt] = val
                    par[nt] = r
        parents.append(par)
        dp = ndp
    best_t = next((t for t in range(p, t_max + 1) if dp[t] <= threshold), None)
    if best_t is None:
        return None
    rs = [0] * p
    t = best_t
    for i in range(p - 1, -1, -1):
        r = parents[i][t]
        rs[i] = r
        t -= r
    return tuple(rs)


def _fmt_r(r):
    r = tuple(r)
    return str(r[0]) if all(x == r[0] for x in r) else f"{min(r)}-{max(r)} mixed"


def best_plan(n, eps, profile, r_max=26, R_max=12):
    """Cheapest certified row (seconds, p, R, r_vector, chain, tv, actions)
    or None.

    ``tv`` is the flat-residual upper bound chain + (R+1) sum_i d_{n_i}(r_i)
    with every arithmetic step rounded UP, so ``tv <= eps`` certifies the
    exhibited action list.  ``r_vector`` may vary by pile (guide section
    5.2): the residual formula is unchanged -- one r per pile, identical
    across rounds -- so per-pile variation is exactly the endorsed flat
    residual evaluated at different pass counts, and minimizes the total
    number of riffle actions.  ``actions`` prices through the production
    ``interpret``; the certificate is paper + exact Python, Lean pending.
    """
    cap = profile.max_riffle_cards
    best = None
    p0 = -(-n // cap)
    for p in range(p0, p0 + 2):
        if p > n:
            continue          # balanced_sizes_p needs p <= n (e.g. cap = 1)
        sizes = balanced_sizes_p(n, p)
        if min(sizes) < 2:
            continue          # every pile must be riffled (2 <= s <= cap)
        rb = RoutingBound(sizes)
        for R in range(1, R_max + 1):
            chain = sqrt_up(rb.chi2(R)) / 2
            if chain >= eps:
                continue
            cands = []
            for r in range(1, r_max + 1):
                tv = chain + (R + 1) * sum(d(s, r) for s in sizes)
                if tv <= eps:
                    cands.append(tuple([r] * p))
                    break
            mv = _mixed_passes(sizes, (eps - chain) / (R + 1), r_max)
            if mv is not None:
                cands.append(mv)
            for r_vec in cands:
                tv = chain + (R + 1) * sum(d(s, r)
                                           for s, r in zip(sizes, r_vec))
                if tv > eps:
                    continue      # float search was optimistic at the edge
                riffles = [Action("riffle", (i, r))
                           for i, r in enumerate(r_vec)]
                acts = list(_setup_cut_actions(sizes))
                for _ in range(R):
                    acts += riffles + [Action("route_fixed", (rb.table,))]
                acts += riffles + _final_stack_actions(p)
                try:
                    sec = interpret(profile, acts, n, model="ideal").total_seconds
                except PlanError:
                    continue
                row = (sec, p, R, r_vec, chain, tv, tuple(acts))
                if best is None or row[:6] < best[:6]:
                    best = row
            if R > 1 and chain < eps / 1000:
                break
    return best


def _phase_error(sizes, passes):
    """Exact TV error of riffling pile i passes[i] times, independent piles:
    1 - prod_i (1 - d(s_i, r_i))."""
    keep = F(1)
    for s, r in zip(sizes, passes):
        keep *= 1 - (d(s, r) if r else F(1))
    return 1 - keep


def _spread(sizes, total):
    """Split `total` passes as evenly as possible, larger piles first."""
    q, extra = divmod(total, len(sizes))
    out = [q] * len(sizes)
    for i in sorted(range(len(sizes)), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def _damped_weights(chain):
    """Per-phase weights, phases ordered by routes still to come:
    w_0 = 1, w_k = min(1, 2 c_{k-1}) for k >= 1 (guide 2, section 2)."""
    return [F(1) if k == 0 else min(F(1), 2 * chain[k - 1])
            for k in range(len(chain) - 1, -1, -1)]


def _damped_tv_bound(sizes, chain, phases):
    """Damped-residual TV bound: c_R + sum_j w_j D_j.  This is exactly the
    product-weighted telescope of the Lean theorem ``weightedTelescope``
    (Shufflemath/Perturbation.lean); every step is exact rational."""
    return chain[-1] + sum(w * _phase_error(sizes, ph)
                           for w, ph in zip(_damped_weights(chain), phases))


def _damped_search(sizes, chain, eps, r_max):
    """Fewest total passes with _damped_tv_bound <= eps (float DP, exact
    recheck).  Returns a tuple of per-phase pass vectors, or None."""
    if chain[-1] >= eps:
        return None
    p, t_max = len(sizes), len(sizes) * r_max
    err = [float(_phase_error(sizes, _spread(sizes, t)))
           for t in range(t_max + 1)]
    budget = float(eps - chain[-1]) * (1 - 1e-9)
    dp, back = {0: 0.0}, []
    for w in map(float, _damped_weights(chain)):
        new, choice = {}, {}
        for t, base in dp.items():
            for extra, e in enumerate(err):
                v = base + w * e
                if v <= budget and v < new.get(t + extra, 9.0):
                    new[t + extra], choice[t + extra] = v, extra
        dp = new
        back.append(choice)
    if not dp:
        return None
    t, phases = min(dp), []
    for choice in reversed(back):
        phases.append(_spread(sizes, choice[t]))
        t -= choice[t]
    phases = tuple(reversed(phases))
    return phases if _damped_tv_bound(sizes, chain, phases) <= eps else None


def best_plan_damped(n, eps, profile, r_max=26, R_max=12):
    """Cheapest certified row under the damped residual, or None.

    Same search shape as `best_plan`, but the residual is
        TV <= c_R + sum_j w_j D_j,   w_0 = 1,  w_k = min(1, 2 c_{k-1}),
    so an error committed in an early riffle phase is damped by the later
    ideal rounds instead of being charged in full (guide 2, section 2;
    docs/planning/proof-strategies/2026-12-23-charged-cuts-and-damped-
    residual.md).  Returns
    (seconds, p, R, phases, chain_R, tv, actions): ``phases[j]`` is the
    per-pile pass vector of riffle phase j and the phases are separated by
    exactly R routes.  The bound is the weightedTelescope form, so the
    Lean side needs no new theorem; the search certificate is paper +
    exact Python.
    """
    cap = profile.max_riffle_cards
    best = None
    p0 = -(-n // cap)
    for p in range(p0, p0 + 2):
        if p > n:
            continue          # balanced_sizes_p needs p <= n (e.g. cap = 1)
        sizes = balanced_sizes_p(n, p)
        if min(sizes) < 2:
            continue          # every pile must be riffled (2 <= s <= cap)
        rb = RoutingBound(sizes)
        chain = [F(1)]
        for R in range(1, R_max + 1):
            chain.append(min(F(1), sqrt_up(rb.chi2(R)) / 2))
            phases = _damped_search(sizes, chain, eps, r_max)
            if phases is None:
                continue
            acts = list(_setup_cut_actions(sizes))
            for j, ph in enumerate(phases):
                if j:
                    acts.append(Action("route_fixed", (rb.table,)))
                acts += [Action("riffle", (i, r))
                         for i, r in enumerate(ph) if r]
            acts += _final_stack_actions(p)
            try:
                sec = interpret(profile, acts, n, model="ideal").total_seconds
            except PlanError:
                continue
            tv = _damped_tv_bound(sizes, chain, phases)
            row = (sec, p, R, phases, chain[-1], tv, tuple(acts))
            if best is None or row[:6] < best[:6]:
                best = row
            if R > 1 and chain[-1] < eps / 1000:
                break
    return best


def plan_plancherel_routing(
    profile: HumanProfile, n: int, eps: F, *,
    r_max: int = 26, R_max: int = 12,
) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None.

    Ideal model only.  Two certified residual families compete and the
    cheaper wins: the flat residual chain + (R+1) sum_i d(s_i, r_i)
    (`best_plan`), and the damped residual c_R + sum_j w_j D_j
    (`best_plan_damped`, the weightedTelescope product form).  Status is
    *paper proof + exact Python certificate*, Lean pending — NOT
    machine-checked, so the planner keeps the overall status BOUNDED
    unless the lower bound catches up.
    """
    flat = best_plan(n, eps, profile, r_max=r_max, R_max=R_max)
    damped = best_plan_damped(n, eps, profile, r_max=r_max, R_max=R_max)
    if flat is not None and (damped is None or (flat[0], flat[5]) <= (damped[0], damped[5])):
        row, kind = flat, "flat"
    elif damped is None:
        return None
    else:
        row, kind = damped, "damped"
    sec, p, R, mid, chain, tv, acts = row
    if kind == "damped":
        note = (f"Plancherel trace certificate (damped residual): p={p} piles, "
                f"R={R} routes, passes/phase={[sum(x) for x in mid]}; "
                f"chain<={float(chain):.3e}, TV<={float(tv):.4e} <= eps; "
                f"bound is the weightedTelescope product form "
                f"(Shufflemath/Perturbation.lean), search paper proof + "
                f"exact Python (experiments/human_shuffle/plancherel.py), "
                f"Lean certificate pending — NOT machine-checked")
    else:
        note = (f"Plancherel trace certificate: p={p} piles, R={R} routes, "
                f"r={_fmt_r(mid)} passes/route; chain<={float(chain):.3e}, "
                f"TV<={float(tv):.4e} <= eps; paper proof + exact Python "
                f"checker (experiments/human_shuffle/plancherel.py), "
                f"Lean pending — NOT machine-checked")
    return sec, tv, acts, (note,)


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, action="append")
    ap.add_argument("--profile", default="reference_constant_time")
    args = ap.parse_args()
    prof = load_profile(str(ROOT / "examples/profiles" / f"{args.profile}.json"))
    for n in args.n or [500]:
        for eps in (F(1, 100), F(1, 1000)):
            best = best_plan(n, eps, prof)
            if best is None:
                print(f"N={n} eps={eps}: not certified by this bound")
                continue
            sec, p, R, r_vec, chain, tv, _acts = best
            print(f"N={n} {args.profile} eps={eps}: U={float(sec):.1f}s  p={p} "
                  f"R={R} routes r={_fmt_r(r_vec)}  chain<={float(chain):.3e} "
                  f"TV<={float(tv):.4e}", flush=True)


if __name__ == "__main__":
    main()
