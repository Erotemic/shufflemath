"""Two-sided residual certificate for routed riffle protocols (ideal model).

Protocol: A_0 T A_1 T ... T A_R, where A_j riffles every pile (pile i r_ij
times) and T is a fixed route.  Write A_j = e + N_j with e the ideal
"uniform inside every pile" kernel, and expand over the set S of phases that
contribute their error N_j.  Three facts bound every term (proofs in
docs/planning/proof-strategies/2026-12-24-two-sided-residual.md):

* contraction: g ideal phases next to an error shrink it by gamma_0 = 1,
  gamma_g = min(1, 2 c_{g-1}).  This holds AFTER an error, and also BEFORE it,
  because N_j annihilates the uniform law;
* cancellation: the part of N_j that is first order in 2^-r only sees slice
  junctions once an ideal phase precedes it, which leaves little of it.  For
  equal piles and a constant table it vanishes entirely as soon as two ideal
  phases lie on either side;
* independent piles: errors combine in chi^2, not by adding pile TVs.

Status: paper proof + exact rational Python, Lean pending.  Searches use
floats; every returned plan is re-verified with exact rationals.
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from typing import Optional, Sequence, Tuple

from ..literature_model_checks import chain as exchange_chain
from ..literature_model_checks import likelihoods
from .actions import Action, PlanError, interpret
from .plancherel import RoutingBound, d, sqrt_up
from .routing import _final_stack_actions, _setup_cut_actions, balanced_sizes_p


@lru_cache(maxsize=None)
def pile_moments(s: int, r: int) -> Tuple[F, F, F]:
    """(chi^2, E[L x], E[x^2]) for r riffles of s cards.

    L is the likelihood ratio to uniform and x = (s/2^r)((s-1)/2 - descents)
    is exactly its first-order part in 2^-r.
    """
    a, f = 2 ** r, factorial(s)
    chi2 = lx = xx = F(0)
    for desc, (count, like) in enumerate(likelihoods(s, r)):
        x = F(s * (s - 1 - 2 * desc), 2 * a)
        chi2 += count * (like - 1) ** 2
        lx += count * like * x
        xx += count * x * x
    return chi2 / f, lx / f, xx / f


def junction_variance(column: Sequence[int]) -> F:
    """Variance of the first-order statistic left after an ideal phase.

    A pile made of ordered slices m_1..m_p (random inside each slice) keeps
    only sum_j avg sign(a, b), a in slice j and b in slice j+1.
    """
    m = [x for x in column if x]
    return (F(1, m[0]) + F(1, m[-1])
            + sum(F(1, a * b) for a, b in zip(m, m[1:]))) / 3


@lru_cache(maxsize=None)
def phase_errors(sizes: Tuple[int, ...], passes: Tuple[int, ...],
                 table: Tuple[Tuple[int, ...], ...]) -> Tuple[F, F, F]:
    """Half L1-norm bounds (D, H, Q) for the phase error N_j.

    D: from any law.  H: when an ideal phase and a route precede it.
    Q: when its first-order part cancels (see :func:`two_sided_bound`).
    """
    if any(r < 1 for r in passes):
        return F(1), F(1), F(1)
    prod, cross, square, keep = F(1), F(0), F(0), F(1)
    for (s, r), mult in Counter(zip(sizes, passes)).items():
        chi2, lx, xx = pile_moments(s, r)
        prod *= (1 + chi2) ** mult
        cross += mult * lx
        square += mult * xx
        keep *= (1 - d(s, r)) ** mult
    left = sum(F(s, 2 * 2 ** r) ** 2 * junction_variance(col)
               for s, r, col in zip(sizes, passes, zip(*table)) if s > 1)
    big = min(1 - keep, sqrt_up(prod - 1) / 2)
    rest = min(big, sqrt_up(prod - 1 - 2 * cross + square) / 2)
    head = min(big, rest + sqrt_up(left) / 2)
    return big, head, rest if constant_route(sizes, table) else head


def constant_route(sizes, table) -> bool:
    return len(set(sizes)) == 1 and len({m for row in table for m in row}) == 1


def two_sided_bound(chain: Sequence, errors: Sequence[Tuple], cancels: bool):
    """TV bound from ideal chain bounds c_0..c_R and per-phase (D_j, H_j, Q_j).

    Sums the bounds of all 2^(R+1) - 1 error terms by a transfer recursion.
    ``state[i][b]`` is the weight of everything up to and including the gap
    before phase i, where b = min(2, ideal phases in that gap).
    Works for Fraction and float inputs alike.
    """
    R = len(errors) - 1
    one = chain[0]                                  # c_0 = 1
    gamma = [one] + [min(one, 2 * chain[g - 1]) for g in range(1, R + 1)]

    def norm(i, before, after):
        if cancels and max(before, after) >= 2:
            return errors[i][2]
        return errors[i][before >= 1]

    total, state = chain[R], []
    for j in range(R + 1):
        cur = [0 * one] * 3
        cur[min(2, j)] += gamma[j]
        for i in range(j):
            gap = j - i - 1
            cur[min(2, gap)] += 2 * gamma[gap] * sum(
                state[i][b] * norm(i, b, gap) for b in range(3))
        state.append(cur)
        total += gamma[R - j] * sum(cur[b] * norm(j, b, R - j) for b in range(3))
    return total


def _spread(sizes, total):
    """Split `total` passes as evenly as possible, larger piles first."""
    q, extra = divmod(total, len(sizes))
    out = [q] * len(sizes)
    for i in sorted(range(len(sizes)), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def _search(sizes, table, chain, eps, r_max, r_min=6):
    """Heuristic: few total passes with two_sided_bound <= eps, or None."""
    R, p = len(chain) - 1, len(sizes)
    if chain[R] >= eps:
        return None
    cancels = constant_route(sizes, table)
    c = [float(x) for x in chain]
    limit = float(eps) * (1 - 1e-9)

    def tv(totals):
        return two_sided_bound(c, [
            tuple(map(float, phase_errors(sizes, _spread(sizes, t), table)))
            for t in totals], cancels)

    start = next((t for t in range(r_min * p, r_max * p + 1)
                  if tv([t] * (R + 1)) <= limit), None)
    if start is None:
        return None
    best = [start] * (R + 1)

    def shift(add, sub, amount):
        new = list(best)
        new[add] += amount
        new[sub] -= amount + 1
        return new

    while True:
        options = [best[:i] + [best[i] - 1] + best[i + 1:]
                   for i in range(R + 1) if best[i] > p]
        value, new = min((tv(o), o) for o in options)
        if value <= limit:
            best = new
            continue
        new = next((o for a in (1, 2, 3, 5, 8, 12) for i in range(R + 1)
                    for j in range(R + 1) if i != j and best[j] - a - 1 >= p
                    for o in [shift(i, j, a)] if tv(o) <= limit), None)
        if new is None:
            return [_spread(sizes, t) for t in best]
        best = new


def _pile_counts(n, cap):
    low = -(-n // cap)
    out = {p for p in (low, low + 1) if p <= n}
    out |= {p for p in range(max(2, low), low + 4) if n % (p * p) == 0}
    return sorted(p for p in out if p >= 2 and n // p >= 2)


def plan_two_sided(profile, n: int, eps: F, *, r_max: int = 26, R_max: int = 12,
                   ) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None."""
    best = None
    for p in _pile_counts(n, profile.max_riffle_cards):
        sizes = tuple(balanced_sizes_p(n, p))
        rb = RoutingBound(sizes)
        table = tuple(map(tuple, rb.table))
        cancels = constant_route(sizes, table)
        chain = [F(1)]
        for R in range(1, R_max + 1):
            if p == 2 and cancels:                 # exact ideal chain
                chain.append(exchange_chain(n, sizes[0], table[0][1], R)[R])
            else:
                chain.append(min(F(1), sqrt_up(rb.chi2(R)) / 2))
            phases = _search(sizes, table, chain, eps, r_max)
            if phases is None:
                continue
            tv = two_sided_bound(
                chain, [phase_errors(sizes, ph, table) for ph in phases],
                cancels)
            if tv > eps:
                continue
            acts = list(_setup_cut_actions(sizes))
            for j, ph in enumerate(phases):
                if j:
                    acts.append(Action("route_fixed", (table,)))
                acts += [Action("riffle", (i, r)) for i, r in enumerate(ph)]
            acts += _final_stack_actions(p)
            try:
                sec = interpret(profile, acts, n, model="ideal").total_seconds
            except PlanError:
                continue
            if best is not None and sec >= best[0]:
                if R > 1 and chain[-1] < eps / 1000:
                    break
                continue
            note = (f"two-sided residual certificate: p={p} piles, R={R} routes, "
                    f"passes/phase={[sum(x) for x in phases]}; "
                    f"chain<={float(chain[-1]):.3e}, TV<={float(tv):.4e} <= eps; "
                    f""
                    f"paper proof + exact Python "
                    f"(experiments/human_shuffle/two_sided.py), "
                    f"Lean pending — NOT machine-checked")
            best = (sec, tv, tuple(acts), (note,))
    return best
