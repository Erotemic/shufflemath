"""Two-sided residual certificate for routed riffle protocols (ideal model).

Protocol: A_0 T_1 A_1 T_2 ... T_R A_R, where A_j riffles every pile (pile i r_ij
times) and T_j is a fixed route: F, the full table, or a cheap swap inside
small groups of piles.  Write A_j = e + N_j with e the ideal "uniform inside every
pile" kernel, and expand over the set of phases that contribute their error N_j.  Three facts bound every term (proofs in
docs/planning/proof-strategies/2026-12-24-two-sided-residual.md):

* contraction: g ideal phases next to an error shrink it by gamma_0 = 1,
  gamma_g = min(1, 2 c), c the ideal bound for the g - 1 routes between the
  ideal phases.  This holds AFTER an error, and also BEFORE it,
  because N_j annihilates the uniform law;
* cancellation: the part of N_j that is first order in 2^-r only sees slice
  junctions once an ideal phase precedes it, which leaves little of it.  With
  equal slices it vanishes entirely after a few ideal phases on either side: two
  if the outer of the two routes is a constant table, three across a split pair;
* resting piles: a small one that swaps all its cards on every route with one big
  pile only ever holds a slice of a freshly riffled pile.  Its order is already
  uniform, so it is never riffled (0 passes);
* independent piles: errors combine in chi^2, not by adding pile TVs.

Status: paper proof + exact rational Python, Lean pending.  Searches use
floats; every returned plan is re-verified with exact rationals.
"""
from __future__ import annotations

import math
from collections import Counter
from decimal import ROUND_CEILING, Context, Decimal
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, islice, product
from math import factorial
from typing import Optional, Sequence, Tuple

from ..literature_model_checks import chain as exchange_chain
from ..literature_model_checks import likelihoods
from .actions import Action, PlanError, interpret
from .plancherel import RoutingBound, d, full_table, split_pairs, sqrt_up
from .routing import (
    _final_stack_actions, _setup_cut_actions, balanced_overlap, balanced_sizes_p)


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

    D: from any law.  H: when an ideal phase and a route by ``table`` precede it.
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
    return big, min(big, rest + sqrt_up(left) / 2), rest


def _kill_depth(tables):
    """How many of these routes, with ideal phases in between, remove the first-order
    error of the phase before them?  inf if it is not shown to vanish.

    The first route must deal equal slices inside groups of piles.  What is left of the
    error is then a sum of parts, one for each pair of places x, y in a group, and
    exchanging x and y in all groups flips the sign of the part.  A route carries such an
    exchange of its source piles to one of its target piles (equal columns), and it
    removes the part if it does not see the exchange at all.
    """
    if not tables:
        return math.inf
    near, p = tables[0], len(tables[0])
    groups = sorted({tuple(j for j, m in enumerate(row) if m) for row in near})
    if (len({m for row in near for m in row} - {0}) != 1
            or sum(map(len, groups)) != p or len(set(map(len, groups))) != 1):
        return math.inf
    worst = 1
    for x, y in combinations(range(len(groups[0])), 2):
        swap = list(range(p))
        for g in groups:
            swap[g[x]], swap[g[y]] = g[y], g[x]
        for depth, table in enumerate(tables[1:], 2):
            seen = [table[i] for i in swap]
            if seen == list(table):
                worst = max(worst, depth)
                break
            places = {}
            for j, col in enumerate(zip(*seen)):
                places.setdefault(col, []).append(j)
            swap = [places[col].pop(0) if places.get(col) else None for col in zip(*table)]
            if None in swap:
                return math.inf
        else:
            return math.inf
    return worst


def cancellations(sizes, tables):
    """Per phase: how many ideal phases before it, and after it, make its first-order
    error cancel?"""
    if len(set(sizes)) > 1:
        return [(math.inf, math.inf)] * (len(tables) + 1)
    turned = [tuple(zip(*t)) for t in tables]
    return [(_kill_depth(turned[:j][::-1]), _kill_depth(tables[j:]))
            for j in range(len(tables) + 1)]


def two_sided_bound(ideal, errors: Sequence[Tuple], cancels: Sequence[Tuple]):
    """TV bound from ideal bounds, per-phase (D_j, H_j, Q_j) and cancellations.

    ``ideal(i, j)`` bounds the ideal protocol that uses only routes i..j.
    Sums the bounds of all 2^(R+1) - 1 error terms by a transfer recursion.
    ``state[i][b]`` is the weight of everything up to and including the gap
    of b ideal phases before phase i.  Works for Fraction and float inputs alike.
    """
    R = len(errors) - 1

    def gamma(i, j):                    # phases i+1..j-1 are ideal
        return min(1, 2 * ideal(i + 2, j - 1)) if j - i > 2 else 1

    def norm(i, before, after):
        if before >= cancels[i][0] or after >= cancels[i][1]:
            return errors[i][2]
        return errors[i][before >= 1]

    total, state = ideal(1, R), []
    for j in range(R + 1):
        cur = [0] * (j + 1)
        cur[j] += gamma(-1, j)
        for i in range(j):
            gap = j - i - 1
            cur[gap] += 2 * gamma(i, j) * sum(
                w * norm(i, b, gap) for b, w in enumerate(state[i]) if w)
        state.append(cur)
        total += gamma(j, R + 1) * sum(w * norm(j, b, R - j) for b, w in enumerate(cur) if w)
    return total


def _spread(sizes, total, active):
    """Split `total` passes evenly over the first `active` piles, larger first."""
    q, extra = divmod(total, active)
    out = [q] * active + [0] * (len(sizes) - active)
    for i in sorted(range(active), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def _search(sizes, tables, active, ideal, eps, r_max, r_min=6):
    """Heuristic: few total passes with two_sided_bound <= eps, or None."""
    R = len(tables)
    if ideal(1, R) >= eps:
        return None
    cancels = cancellations(sizes, tables)
    c = {(i, j): float(ideal(i, j)) for i in range(1, R + 1) for j in range(i, R + 1)}
    limit = float(eps) * (1 - 1e-9)

    @lru_cache(maxsize=None)
    def errors(j, total):
        return tuple(map(float, phase_errors(
            sizes, _spread(sizes, total, active), tables[max(0, j - 1)])))

    def tv(totals):
        return two_sided_bound(lambda i, j: c[i, j],
                               [errors(j, t) for j, t in enumerate(totals)], cancels)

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
    """(sizes, F table, number of riffled piles) of every protocol to try."""
    for p in _pile_counts(n, cap):
        sizes = tuple(balanced_sizes_p(n, p))
        yield sizes, full_table(sizes), p
    small = n - cap
    if 0 < small <= cap - small:
        yield (cap, small), ((cap - small, small), (small, 0)), 1
    big, small = divmod(n, cap)
    if big >= 2 and 0 < small <= min(2, cap // 2):      # more cards mix too slowly
        sizes = (cap,) * big + (small,)
        yield sizes, _resting_table(sizes), big


def _resting_table(sizes):
    """Deal the big piles evenly, but swap the small last pile as a block with a
    slice of the first, so that its order is always uniform and it can rest."""
    *big, small = sizes
    table = [list(row) for row in balanced_overlap(big)]
    # Pile 0 keeps back `small` cards: `less` from each of its cells, in its row and
    # its column; the others make up for it among themselves.
    whole, extra = divmod(small, len(big))
    first, *less = (whole + (i < extra) for i in range(len(big)))
    table[0][0] -= first
    for i, row in enumerate(balanced_overlap(less), 1):
        table[0][i] -= less[i - 1]
        table[i][0] -= less[i - 1]
        table[i][1:] = map(sum, zip(table[i][1:], row))
    return (*((*row, 0 if i else small) for i, row in enumerate(table)),
            (small, *[0] * len(big)))


def _words(R, p):
    """Words of R full routes; those with one swap route among them; those with
    full routes replaced by a split pair, a route inside and one across groups."""
    yield "F" * R
    for g in range(2, min(5, p // 2) + 1):
        for i in range(R + 1):
            yield "F" * i + str(g) + "F" * (R - i)
    if p >= 8 and R <= 4:
        for pair in split_pairs(p):
            if pair[0].isdigit() and max(int(pair[0]), p // int(pair[0])) <= 5:
                yield from map("".join, islice(product((pair, "F"), repeat=R), 2 ** R - 1))


def plan_two_sided(profile, n: int, eps: F, *, r_max: int = 26, R_max: int = 12,
                   ) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None."""
    best = None
    for sizes, table, active in _layouts(n, profile.max_riffle_cards):
        p = len(sizes)
        if p == 2:                                 # exact ideal chain
            small = sizes.index(min(sizes))
            chain = exchange_chain(n, sizes[small], table[0][1], R_max)
            tables = {"F": table}

            def ideal_tv(word):
                return chain[len(word)]
        else:
            bound = RoutingBound(sizes, table)
            ideal_tv, tables = lru_cache(maxsize=None)(bound.tv), bound.tables

        def cost(word, phases):
            acts = list(_setup_cut_actions(sizes))
            for j, ph in enumerate(phases):
                if j:
                    acts.append(Action("route_fixed", (tables[word[j - 1]],)))
                acts += [Action("riffle", (i, r)) for i, r in enumerate(ph) if r]
            acts += _final_stack_actions(p)
            return interpret(profile, acts, n, model="ideal").total_seconds, acts

        # No phase does with fewer passes than this unless its neighbours damp it;
        # used only to skip words whose handling is already too expensive.
        fewest = next(r for r in range(1, r_max + 1) if phase_errors(
            sizes, _spread(sizes, r * active, active), table)[2] <= eps)
        light = _spread(sizes, fewest * active, active)

        for R in range(1, R_max + 1):
            # a resting pile must move as a block, which swaps would break up
            for word in _words(R, p) if active == p else ["F" * R]:
                def ideal(i, j):
                    return ideal_tv(word[i - 1:j])

                used = [tables[w] for w in word]
                try:
                    if best and cost(word, [light] * (len(word) + 1))[0] >= best[0]:
                        continue
                    phases = _search(sizes, used, active, ideal, eps, r_max)
                    if phases is None:
                        continue
                    sec, acts = cost(word, phases)
                except PlanError:
                    continue
                if best is not None and sec >= best[0]:
                    continue
                errors = [phase_errors(sizes, ph, used[max(0, j - 1)])
                          for j, ph in enumerate(phases)]
                tv = two_sided_bound(ideal, errors, cancellations(sizes, used))
                if tv > eps:
                    continue
                note = (f"two-sided residual certificate: piles={_show(sizes)}, "
                        f"routes={word}, passes/phase={[sum(x) for x in phases]}; "
                        f"chain<={_up(ideal_tv(word), 3)}, "
                        f"TV<={_up(tv, 4)} <= eps; paper proof + exact Python "
                        f"(experiments/human_shuffle/two_sided.py), "
                        f"Lean pending — NOT machine-checked")
                best = (sec, tv, tuple(acts), (note,))
            if best is not None and ideal_tv("F" * R) < eps / 1000:
                break
    return best


def _up(x, digits):
    """x in scientific notation, rounded up."""
    return format(Decimal(math.nextafter(float(x), math.inf)).normalize(
        Context(prec=digits + 1, rounding=ROUND_CEILING)), f".{digits}e")


def _show(sizes):
    return "+".join(f"{m}x{s}" for s, m in Counter(sizes).items())
