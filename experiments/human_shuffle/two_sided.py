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
* resting piles: with two piles, a small one that swaps all its cards on every
  route only ever holds a slice of a freshly riffled pile.  Its order is already
  uniform, so it is never riffled (0 passes);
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
from .routing import (_final_stack_actions, _setup_cut_actions, balanced_overlap,
                      balanced_sizes_p)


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
    A pile with 0 passes rests.  Its cards may still lie in a fixed order when
    phase 1 starts, so its slice counts as slices of one card.
    """
    prod, cross, square, keep = F(1), F(0), F(0), F(1)
    for (s, r), mult in Counter(zip(sizes, passes)).items():
        if r == 0:
            continue
        chi2, lx, xx = pile_moments(s, r)
        prod *= (1 + chi2) ** mult
        cross += mult * lx
        square += mult * xx
        keep *= (1 - d(s, r)) ** mult
    left = F(0)
    for s, r, col in zip(sizes, passes, zip(*table)):
        if s > 1 and r:
            slices = [x for m, q in zip(col, passes) for x in ([m] if q else [1] * m)]
            left += F(s, 2 * 2 ** r) ** 2 * junction_variance(slices)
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


def _spread(sizes, total, active):
    """Split `total` passes evenly over the first `active` piles, larger first."""
    q, extra = divmod(total, active)
    out = [q] * active + [0] * (len(sizes) - active)
    for i in sorted(range(active), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def _search(sizes, table, active, chain, eps, r_max, r_min=6):
    """Heuristic: few total passes with two_sided_bound <= eps, or None."""
    R = len(chain) - 1
    if chain[R] >= eps:
        return None
    cancels = constant_route(sizes, table)
    c = [float(x) for x in chain]
    limit = float(eps) * (1 - 1e-9)

    def tv(totals):
        return two_sided_bound(c, [
            tuple(map(float, phase_errors(sizes, _spread(sizes, t, active), table)))
            for t in totals], cancels)

    start = next((t for t in range(r_min * active, r_max * active + 1)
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
                   for i in range(R + 1) if best[i] > active]
        value, new = min((tv(o), o) for o in options)
        if value <= limit:
            best = new
            continue
        new = next((o for a in (1, 2, 3, 5, 8, 12) for i in range(R + 1)
                    for j in range(R + 1) if i != j and best[j] - a - 1 >= active
                    for o in [shift(i, j, a)] if tv(o) <= limit), None)
        if new is None:
            return [_spread(sizes, t, active) for t in best]
        best = new


def _pile_counts(n, cap):
    low = -(-n // cap)
    out = {p for p in (low, low + 1) if p <= n}
    out |= {p for p in range(max(2, low), low + 4) if n % (p * p) == 0}
    return sorted(p for p in out if p >= 2 and n // p >= 2)


def _layouts(n, cap):
    """(sizes, table, number of riffled piles) of every protocol to try."""
    for p in _pile_counts(n, cap):
        sizes = tuple(balanced_sizes_p(n, p))
        yield sizes, tuple(map(tuple, balanced_overlap(sizes))), p
    small = n - cap
    if 0 < small <= cap - small:
        yield (cap, small), ((cap - small, small), (small, 0)), 1


def plan_two_sided(profile, n: int, eps: F, *, r_max: int = 26, R_max: int = 12,
                   ) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None."""
    best = None
    for sizes, table, active in _layouts(n, profile.max_riffle_cards):
        p = len(sizes)
        cancels = constant_route(sizes, table)
        if p == 2:                                 # exact ideal chain
            small = sizes.index(min(sizes))
            ideal = exchange_chain(n, sizes[small], table[0][1], R_max).__getitem__
        else:
            ideal = RoutingBound(sizes, table).tv
        chain = [F(1)]
        for R in range(1, R_max + 1):
            chain.append(ideal(R))
            phases = _search(sizes, table, active, chain, eps, r_max)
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
                acts += [Action("riffle", (i, r)) for i, r in enumerate(ph) if r]
            acts += _final_stack_actions(p)
            try:
                sec = interpret(profile, acts, n, model="ideal").total_seconds
            except PlanError:
                continue
            if best is not None and sec >= best[0]:
                if R > 1 and chain[-1] < eps / 1000:
                    break
                continue
            note = (f"two-sided residual certificate: piles={_show(sizes)}, "
                    f"R={R} routes, passes/phase={[sum(x) for x in phases]}; "
                    f"chain<={float(chain[-1]):.3e}, TV<={float(tv):.4e} <= eps; "
                    f"paper proof + exact Python "
                    f"(experiments/human_shuffle/two_sided.py), "
                    f"Lean pending — NOT machine-checked")
            best = (sec, tv, tuple(acts), (note,))
    return best


def _show(sizes):
    return "+".join(f"{m}x{s}" for s, m in Counter(sizes).items())
