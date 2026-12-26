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
* independent piles: errors combine in chi^2, not by adding pile TVs;
* L2: between ideal stretches an error counts with its operator norm on L2, which is
  that of one pile and far below its L1 norm: 0.0014 against 0.05 for 11 passes on
  20 piles of 50.  Every error term takes the smaller of the two bounds.

A riffle may fail with probability ``fault`` (see ``faulty.py``).  All of the above is linear
in the law of each phase, so only the numbers of one pile change: averages over the
passes that work.

Status: paper proof + exact rational Python, Lean pending.  Searches use
floats; every returned plan is re-verified with exact rationals.
"""
from __future__ import annotations

import math
from collections import Counter
from decimal import ROUND_CEILING, Context, Decimal
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, islice, permutations, product
from math import comb, factorial
from operator import mul
from typing import Optional, Sequence, Tuple

from ..literature_model_checks import chain as exchange_chain
from .actions import Action, PlanError, interpret
from .faulty import average_likelihoods, cutoff, pile_tv, working
from .plancherel import RoutingBound, full_table, split_pairs, sqrt_up
from .routing import (
    _final_stack_actions, _setup_cut_actions, balanced_overlap, balanced_sizes_p)


def _likelihoods(s, r, fault):
    return average_likelihoods(s, r, fault, cutoff(s, r, fault))


@lru_cache(maxsize=None)
def _power(s: int, r: int, fault: F, e: int = 1) -> F:
    """E 2^(-e k) over the number k of passes that work."""
    return sum(w / 2 ** (e * k) for k, w in working(r, fault, cutoff(s, r, fault))[1])


@lru_cache(maxsize=None)
def pile_moments(s: int, r: int, fault: F = F(0)) -> Tuple[F, F, F]:
    """(chi^2, E[L x], E[x^2]) for r riffles of s cards.

    L is the likelihood ratio to uniform and x = (s/2^r)((s-1)/2 - descents)
    is exactly its first-order part in 2^-r.
    """
    unit, f = _power(s, r, fault), factorial(s)
    chi2 = lx = xx = F(0)
    for desc, (count, like) in enumerate(_likelihoods(s, r, fault)):
        x = unit * F(s * (s - 1 - 2 * desc), 2)
        chi2 += count * (like - 1) ** 2
        lx += count * like * x
        xx += count * x * x
    return chi2 / f, lx / f, xx / f


@lru_cache(maxsize=None)
def _one_card(s: int, r: int):
    """2^(s r) P(place i receives card j) for r riffles, as integers."""
    if r > 1:
        half, one = _one_card(s, r - 1), tuple(zip(*_one_card(s, 1)))
        return tuple(tuple(sum(map(mul, row, col)) for col in one) for row in half)
    out = [[0] * s for _ in range(s)]
    for i in range(s):      # by the last coin word: z equal letters above i, or z below
        for z in range(i + 1):
            out[i][z] += comb(i, z) << (s - 1 - i)
        for z in range(s - i):
            out[i][i + z] += comb(s - 1 - i, z) << i
    return tuple(map(tuple, out))


#: (s, r) -> squared Frobenius norms of r riffles of s cards on unordered pairs of cards, for even
#: and for odd functions: ``pair_norms.c``, in doubles.  From 9 passes on they gain under 1%.
#: An entry of r passes sums nonnegative terms, at most 17^3 for one pass and 1225 more per product, so it is
#: off by r (4913 + 1225 + 200) 2^-53, relative; for r <= 8 a square norm (about 1) by less than 1.2e-11.
PAIR_NORMS = {(50, 5): (F("1.00917102734068"), F("0.01652001695153")),
              (50, 6): (F("1.00216700845468"), F("0.00420361280811")),
              (50, 7): (F("1.00053258408292"), F("0.00105670769040")),
              (50, 8): (F("1.00013254822676"), F("0.00026456258176"))}
PAIR_ROUNDING = F(3, 10 ** 11)


@lru_cache(maxsize=None)
def operator_error(s: int, r: int, fault: F = F(0)) -> F:
    """Bound on the L2 operator norm of r riffles of s cards, minus uniform.

    By irreducible representations.  Degree 1 is the one-card matrix.  The sign and its
    product with degree 1 have entries below a^-(s-3)/2, by exchanging neighbours.  All
    others have dimension >= s (s-3) / 2 for s >= 9 (Rasala) and share the rest of chi^2.

    Where ``PAIR_NORMS`` knows the two of degree 2, each has its own norm: both occur once in the
    functions of a pair of cards.  Then the rest has dimension >= s (s-1) (s-5) / 6, except the
    conjugates of degree 2, with entries below a^-(s-5)/2.
    """
    if r == 0:
        return F(0)
    chi2 = pile_moments(s, r, fault)[0]
    if s < 9:
        return sqrt_up(chi2)
    law = working(r, fault, cutoff(s, r, fault))[1]
    if any(k == 0 for k, _ in law):
        return F(1)
    top = 2 ** (s * r)
    parts = [(w, 2 ** (s * (r - k)), _one_card(s, k)) for k, w in law]
    one = sum(sum(w * scale * m[i][j] for w, scale, m in parts) ** 2
              for i in range(s) for j in range(s)) / top ** 2 - 1
    signs = s * s * _power(s, r, fault, s - 3)
    if fault or (s, r) not in PAIR_NORMS:
        return sqrt_up(max(one, (chi2 - (s - 1) * one) / F(s * (s - 3), 2), signs))
    even, odd = PAIR_NORMS[s, r]
    even, odd = even - 1 - one, odd - one
    rest = (chi2 - (s - 1) * one - F(s * (s - 3), 2) * (even - PAIR_ROUNDING)
            - F((s - 1) * (s - 2), 2) * (odd - PAIR_ROUNDING)) / F(s * (s - 1) * (s - 5), 6)
    return sqrt_up(max(one, even + PAIR_ROUNDING, odd + PAIR_ROUNDING, rest, signs,
                       F((s * (s - 1)) ** 2, 2 ** (r * (s - 5)))))


def junction_variance(before: Sequence[int], after: Sequence[int] = ()) -> F:
    """Variance of the first-order statistic left between ideal phases.

    A pile made of ordered slices m_1..m_p (random inside each slice) keeps
    only sum_j avg sign(a, b), a in slice j and b in slice j+1.  With an ideal phase behind the
    next route the sign compares not places but the slices, of sizes ``after``, that a and b
    are dealt to.  Slices of one card stand for no ideal phase on that side.
    """
    m = [x for x in before if x]
    differ, shared = F(1), F(1, 3)      # E sign(a, b)^2 and E sign(a, b) sign(a, c)
    if after and sum(m) > 2:
        s, less = sum(m), 0
        differ -= F(sum(k * (k - 1) for k in after), s * (s - 1))
        shared = F(0)
        for k in after:
            more = s - k - less
            shared += F(k * ((more - less) ** 2 - more - less), s * (s - 1) * (s - 2))
            less += k
    return (sum((differ + (a + b - 2) * shared) / (a * b) for a, b in zip(m, m[1:]))
            - 2 * shared * sum(F(1, x) for x in m[1:-1]))


@lru_cache(maxsize=None)
def _sign_mean(edges) -> F:
    """E prod sign(x_v - x_u) over ``edges`` (u, v), for independent uniform x."""
    names = sorted({v for e in edges for v in e})
    total = 0
    for order in permutations(range(len(names))):
        x = dict(zip(names, order))
        total += (-1) ** sum(x[u] > x[v] for u, v in edges)
    return F(total, factorial(len(names)))


def _mean_of_signs(edges) -> F:
    """:func:`_sign_mean`, one connected part at a time, up to renaming."""
    out, edges = F(1), list(edges)
    while edges:
        part, reach = [edges.pop(0)], None
        while reach != (reach := {v for e in part for v in e}):
            part += [e for e in edges if reach & set(e)]
            edges = [e for e in edges if not reach & set(e)]
        if len(part) % 2:       # x -> 1 - x flips the sign
            return F(0)
        names = {}
        out *= _sign_mean(tuple((names.setdefault(u, len(names)), names.setdefault(v, len(names)))
                                for u, v in part))
    return out


@lru_cache(maxsize=None)
def descent_square_variance(slices: Tuple[int, ...]) -> F:
    """Var E[c^2 | contents of the slices], c = descents - (s - 1) / 2, s = sum(slices).

    The order inside each slice is uniform.  Then c^2 is a constant plus half the sum of
    sign * sign over pairs of gaps, and a pair keeps a part that depends on the contents only if both
    gaps are junctions of slices, or one is and the other shares a place with it: exchanging
    the two places of any other gap flips the sign.  Two copies with the same contents and
    independent orders give the variance.
    """
    where = [j for j, m in enumerate(slices) for _ in range(m)]
    s = len(where)
    joint = [i for i in range(s - 1) if where[i] != where[i + 1]]
    pairs = {(i, j) for i, j in combinations(joint, 2)}
    pairs |= {tuple(sorted((i, j))) for i in joint for j in (i - 1, i + 1) if 0 <= j < s - 1}
    # places matter only through their slice: count equal terms once
    terms = Counter()
    for i, j in pairs:
        names, count = {}, Counter()
        for x in (i, i + 1, j, j + 1):
            if x not in names:
                names[x] = (where[x], count[where[x]])
                count[where[x]] += 1
        terms[(names[i], names[i + 1]), (names[j], names[j + 1])] += 1
    touched = {t: {j for e in t for j, _ in e} for t in terms}
    total, shapes = F(0), Counter()
    for (t, k), (t2, k2) in product(terms.items(), repeat=2):
        if touched[t] & touched[t2]:        # else independent
            names, sizes = {}, []
            for j in (j for e in (*t, *t2) for j, _ in e):
                if j not in names:
                    names[j] = len(names)
                    sizes.append(slices[j])
            key = [tuple(tuple((names[j], x) for j, x in e) for e in u) for u in (t, t2)]
            shapes[(*key, tuple(sizes))] += k * k2
    for (t, t2, sizes), k in shapes.items():
        total += k * (_coupled(t, t2, sizes) - _mean_of_signs(t) * _mean_of_signs(t2))
    return total / 4


@lru_cache(maxsize=None)
def dealt_square_variance(slices: Tuple[int, ...]) -> F:
    """Var E[c^2 | the slice that each card is dealt to], with uniform order inside slices.

    Write the slices as a word, one letter a card.  Averaging gives
    4 E[c^2 | word] = s - 1 + X^2 - D - 2 T / 3, X the sum of sign(next letter - letter), D the
    number of unequal neighbours and T that of three equal letters in a row.  Moments
    of D + 2 T / 3 by a walk through the words, which is short for up to three slices.
    """
    p, one = len(slices), (0,) * len(slices)
    if p > 3:
        s = sum(slices)         # not averaged
        f = factorial(s)
        return sum(count * (F(s - 1 - 2 * k, 2) ** 2 - F(s + 1, 12)) ** 2
                   for k, (count, _) in enumerate(average_likelihoods(s, 1, F(0)))) / f
    states = {(one, None, None, 0): (1, 0, 0)}      # moments of 3 D + 2 T
    for _ in range(sum(slices)):
        new = {}
        for (used, b, a, x), (m0, m1, m2) in states.items():
            for c in range(p):
                if used[c] == slices[c]:
                    continue
                step = 0 if b is None else 3 * (b != c) + 2 * (a == b == c)
                key = (used[:c] + (used[c] + 1,) + used[c + 1:], c, b,
                       x if b is None else x + (c > b) - (c < b))
                n0, n1, n2 = new.get(key, (0, 0, 0))
                new[key] = (n0 + m0, n1 + m1 + step * m0, n2 + m2 + 2 * step * m1 + step * step * m0)
        states = new
    words = sum(m0 for m0, _, _ in states.values())
    mean = square = 0
    for (*_, x), (m0, m1, m2) in states.items():
        mean += 3 * x * x * m0 - m1
        square += 9 * x ** 4 * m0 - 6 * x * x * m1 + m2
    return (F(square, words) - F(mean, words) ** 2) / 144


@lru_cache(maxsize=None)
def _coupled(t, t2, slices) -> F:
    """E of the product of two terms whose places hold elements of the same slices, drawn
    independently: sum over the ways in which elements of the two draws coincide."""
    mine, other = ({}, {})
    for places, term in ((mine, t), (other, t2)):
        for v in {v for e in term for v in e}:
            places.setdefault(v[0], []).append(v)
    options = []
    for j, right in other.items():
        left, m, ways = mine.get(j, []), slices[j], []
        for k in range(min(len(left), len(right)) + 1):
            fresh = len(right) - k
            if m - len(left) < fresh:
                continue
            p = F(math.perm(m - len(left), fresh), math.perm(m, len(right)))
            ways += [(p, dict(zip(chosen, image))) for chosen in combinations(right, k)
                     for image in permutations(left, k)]
        options.append(ways)
    total = F(0)
    for combo in product(*options):
        p, same = F(1), {}
        for q, match in combo:
            p *= q
            same.update(match)
        rename = lambda v: same.get(v, ("new", *v))
        total += p * _mean_of_signs((*t, *((rename(u), rename(v)) for u, v in t2)))
    return total


@lru_cache(maxsize=None)
def _expansion(s: int, r: int, fault: F = F(0)) -> Tuple[F, F]:
    """L = 1 + x + K (c^2 - E c^2) / 4^r + z for r riffles of s cards: (K / 4^r, E[z^2])."""
    unit, f = s * _power(s, r, fault), factorial(s)
    second, mean, zz = comb(s, 2) * _power(s, r, fault, 2), F(s + 1, 12), F(0)
    for desc, (count, like) in enumerate(_likelihoods(s, r, fault)):
        c = F(s - 1 - 2 * desc, 2)
        zz += count * (like - 1 - unit * c - second * (c * c - mean)) ** 2
    return second, zz / f


@lru_cache(maxsize=None)
def phase_errors(sizes: Tuple[int, ...], passes: Tuple[int, ...],
                 table: Tuple[Tuple[int, ...], ...],
                 after: Tuple[Tuple[int, ...], ...], fault: F = F(0)) -> Tuple[F, ...]:
    """Bounds (D, H, Q, O, P, A, B) for the phase error N_j: half L1 norms, and in L2.

    D: from any law.  H: when an ideal phase and a route by ``table`` precede it.
    Q: when its first-order part cancels, and a route by ``after`` and an ideal phase follow.
    O: the operator norm on L2, the largest of any pile.
    P: Q when an ideal phase and a route by ``table`` precede it, too.
    A: when a route by ``after`` and an ideal phase follow it.
    B: H and A at once.
    A pile with 0 passes rests.  Its cards may still lie in a fixed order when
    phase 1 starts, so its slice counts as slices of one card.

    With faults, the chance that a pile falls below its ``cutoff`` is added to each, since no
    norm of a difference of two phases exceeds 1.
    """
    prod, cross, square, keep, sure = F(1), F(0), F(0), F(1), F(1)
    for (s, r), mult in Counter(zip(sizes, passes)).items():
        if r == 0:
            continue
        chi2, lx, xx = pile_moments(s, r, fault)
        least = cutoff(s, r, fault)
        sure *= (1 - working(r, fault, least)[0]) ** mult
        prod *= (1 + chi2) ** mult
        cross += mult * lx
        square += mult * xx
        keep *= (1 - pile_tv(s, r, fault, least)) ** mult
    # Behind an ideal phase: what the slices leave of the first order, and of the rest.
    left, tail, both, extra = F(0), F(0), F(1), F(0)
    follow, between, extra2, tail2 = F(1), F(1), F(0), F(0)

    def split(cells):       # the cards of a resting pile keep their order
        return tuple(x for m, q in zip(cells, passes) for x in ([m] if q else [1] * m) if x)

    for s, r, col, row in zip(sizes, passes, zip(*table), after):
        if s > 1 and r:
            slices, dealt = split(col), split(row)
            unit = (F(s, 2) * _power(s, r, fault)) ** 2
            first = unit * junction_variance(slices)
            second, zz = _expansion(s, r, fault)
            even = second ** 2 * descent_square_variance(slices)
            z = sqrt_up(zz)
            left += first
            tail += (sqrt_up(even) + z) ** 2
            whole = (sqrt_up(first + even) + z) ** 2      # odd and even parts are orthogonal
            both *= 1 + whole
            chi2, lx, xx = pile_moments(s, r, fault)
            later = min(sqrt_up(chi2 - 2 * lx + xx),
                        sqrt_up(second ** 2 * dealt_square_variance(dealt)) + z)
            total = (sqrt_up(unit * junction_variance([1] * s, dealt)) + later) ** 2
            follow *= 1 + total
            extra2 += total
            tail2 += later ** 2
            between *= 1 + (sqrt_up(unit * junction_variance(slices, dealt))
                            + sqrt_up(even) + z) ** 2
            extra += whole
    big = min(1 - keep, sqrt_up(prod - 1) / 2)
    rest = min(big, sqrt_up(prod - 1 - 2 * cross + square) / 2)
    head = min(big, rest + sqrt_up(left) / 2, sqrt_up(both - 1) / 2)
    ahead = min(big, sqrt_up(follow - 1) / 2)
    out = (big, head, min(rest, sqrt_up(follow - 1 - extra2 + tail2) / 2),
           max(operator_error(s, r, fault) for s, r in set(zip(sizes, passes))),
           min(rest, sqrt_up(both - 1 - extra + tail) / 2),
           ahead, min(head, ahead, sqrt_up(between - 1) / 2))
    return tuple(x + 1 - sure for x in out)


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


def error_terms(ideal, cancels, l2=None):
    """The 2^(R+1) - 1 error terms, each as (phases, constant, which, l2 constant).

    Phases S contribute their error N_j, the others are ideal.  With the bounds of
    :func:`phase_errors` the term is at most ``constant * prod errors[j][which]``, by
    contraction in L1, and ``l2 constant * prod errors[j][O]``: the L2 norm of the ideal
    stretches between the errors times the operator norms of the errors.
    ``ideal(i, j)`` bounds the TV of the ideal protocol of routes i..j; ``l2`` takes a tuple
    of such stretches (i, j) and bounds half the L2 norm of their product.
    """
    R, out = len(cancels) - 1, []
    for size in range(1, R + 2):
        for S in combinations(range(R + 1), size):
            ends = [-1, *S, R + 1]
            gaps = [j - i - 1 for i, j in zip(ends, ends[1:])]
            stretches = tuple((i + 2, j - 1) for i, j in zip(ends, ends[1:]) if j - i > 2)
            const = 2 ** (size - 1)
            for i, j in stretches:
                const *= min(1, 2 * ideal(i, j))
            which = [(4 if b else 2) if b >= cancels[j][0] or a >= cancels[j][1]
                     else (6 if a else 1) if b else (5 if a else 0)
                     for j, b, a in zip(S, gaps, gaps[1:])]
            out.append((S, const, which, l2(stretches) if l2 and stretches else math.inf))
    return out


def two_sided_bound(ideal, errors: Sequence[Tuple], cancels: Sequence[Tuple], l2=None,
                    terms=None):
    """TV bound: the ideal protocol plus the sum of all :func:`error_terms`."""
    total = ideal(1, len(errors) - 1)
    for S, first, which, second in terms or error_terms(ideal, cancels, l2):
        for j, k in zip(S, which):
            first *= errors[j][k]
        if second < math.inf:
            for j in S:
                second *= errors[j][3]
        total += min(first, second)
    return total


def _spread(sizes, total, active):
    """Split `total` passes evenly over the first `active` piles, larger first."""
    q, extra = divmod(total, active)
    out = [q] * active + [0] * (len(sizes) - active)
    for i in sorted(range(active), key=lambda i: -sizes[i])[:extra]:
        out[i] += 1
    return tuple(out)


def _errors(sizes, tables, j, passes, fault):
    """`phase_errors` of phase j, between the routes before and after it.  ``tables`` has one
    entry per route: a split pair in a word is two of them."""
    return phase_errors(sizes, passes, tables[max(0, j - 1)], tables[min(j, len(tables) - 1)], fault)


def certified_tv(sizes, tables, phases, ideal, l2=None, fault=F(0)):
    """Exact two-sided bound of a whole plan: ``phases[j]`` passes per pile, then ``tables[j]``."""
    assert len(phases) == len(tables) + 1
    errors = [_errors(sizes, tables, j, ph, fault) for j, ph in enumerate(phases)]
    return two_sided_bound(ideal, errors, cancellations(sizes, tables), l2)


def _search(sizes, tables, active, ideal, eps, r_max, l2=None, r_min=5,
            fault=F(0)):
    """Heuristic: few total passes with two_sided_bound <= eps, or None."""
    R = len(tables)
    if ideal(1, R) >= eps:
        return None
    cancels = cancellations(sizes, tables)
    c = {(i, j): float(ideal(i, j)) for i in range(1, R + 1) for j in range(i, R + 1)}
    limit = float(eps) * (1 - 1e-9)
    terms = [(S, float(x), which, float(y)) for S, x, which, y in
             error_terms(lambda i, j: c[i, j], cancels, l2)]

    @lru_cache(maxsize=None)
    def errors(j, total):
        return tuple(map(float, _errors(sizes, tables, j, _spread(sizes, total, active), fault)))

    def tv(totals):
        return two_sided_bound(lambda i, j: c[i, j],
                               [errors(j, t) for j, t in enumerate(totals)], cancels,
                               terms=terms)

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
        table = _resting_table(sizes)
        if min(map(min, table)) >= 0:                   # tiny piles may not have the cards
            yield sizes, table, big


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
                   fault: F = F(0)) -> Optional[Tuple[F, F, Tuple[Action, ...], Tuple[str, ...]]]:
    """Planner candidate (cost, tv_upper, actions, notes) or None."""
    best = None
    r_max = math.ceil(r_max / (1 - math.log2(1 + fault)))
    for sizes, table, active in _layouts(n, profile.max_riffle_cards):
        p = len(sizes)
        bound = RoutingBound(sizes, table)
        ideal_tv, tables = lru_cache(maxsize=None)(bound.tv), bound.tables
        if p == 2:                                 # exact ideal chain
            chain = exchange_chain(n, min(sizes), table[0][1], R_max)

            def ideal_tv(word):
                return chain[len(word)]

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
            sizes, _spread(sizes, r * active, active), table, table, fault)[3] <= 20 * eps)
        light = _spread(sizes, fewest * active, active)

        for R in range(1, R_max + 1):
            # a resting pile must move as a block, which swaps would break up
            for word in _words(R, p) if active == p else ["F" * R]:
                def ideal(i, j):
                    return ideal_tv(word[i - 1:j])

                def l2(stretches):
                    return bound.l2(*sorted(word[i - 1:j] for i, j in stretches))

                used = [tables[w] for w in word]
                try:
                    if best and cost(word, [light] * (len(word) + 1))[0] >= best[0]:
                        continue
                    phases = _search(sizes, used, active, ideal, eps, r_max, l2,
                                     fault=fault)
                    if phases is None:
                        continue
                    sec, acts = cost(word, phases)
                except PlanError:
                    continue
                if best is not None and sec >= best[0]:
                    continue
                tv = certified_tv(sizes, used, phases, ideal, l2, fault)
                if tv > eps:        # the search uses floats, this does not
                    continue
                note = (f"two-sided residual certificate: piles={_show(sizes)}, "
                        f"routes={word}, passes/phase={[sum(x) for x in phases]}; "
                        f"chain<={_up(ideal_tv(word), 3)}, "
                        f"TV<={_up(tv, 4)} <= eps; "
                        + (f"riffles fail with probability {fault}; " if fault else "")
                        + ("paper proof + exact Python " if set(word) == {"F"} else
                           "paper proof + Python with split routes in doubles, rounding proved ")
                        + f"(experiments/human_shuffle/two_sided.py), "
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
