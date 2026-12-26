"""One big pile and one or two resting cards: a certificate by degree (ideal and failing riffles).

Protocol: A_0 T A_1 T ... T A_R.  A_j riffles the pile of s cards r_j times, T swaps the b resting
cards with the bottom b of the pile.  The L2 distance from uniform splits over the irreducibles of
S_n, n = s + b, by degree (n minus the first row).  Write A_j = e + E_j, e the perfectly mixed pile.

* degree 1: the product of the one-card kernels, n x n;
* degree 2: e has rank one on each of the two irreducibles if b = 2 and vanishes if b = 1.
  Sorting by the last phase that contributes e leaves one product of two vector norms per phase,
  and the term with E_j in every phase;
* degree 3 and more: e vanishes, only that last term is left.  It is bounded by chi^2 of one phase
  times the operator norms (``operator_error``) of the others.

Proof: docs/planning/proof-strategies/2026-12-25-resting-cards.md.  Status: paper proof + Python
(doubles with a proved error bound, ``Resting.rounding``), Lean pending.
"""
from __future__ import annotations

import math
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, sqrt
from operator import mul

from .actions import Action, PlanError, interpret
from .routing import _final_stack_actions, _setup_cut_actions
from .two_sided import operator_error, pile_moments

UNIT = 2.0 ** -53


def _dot(x, y):
    return sum(map(mul, x, y))


def _apply(m, x):
    return [_dot(row, x) for row in m]


@lru_cache(maxsize=None)
def one_pass(s: int, fault: F = F(0)):
    """Kernels (place, card) of one pass on one card and on unordered pairs, the latter for
    functions that are even and odd under exchange of the two cards.

    Every place draws a fair coin; heads take the top packet in order, tails the rest.
    """
    b = [[comb(n, k) / 2 ** n for k in range(n + 1)] for n in range(s + 1)]
    pairs = {p: k for k, p in enumerate(combinations(range(s), 2))}
    keep, p0 = float(fault), 1 - float(fault)
    one = [[keep * (i == j) for j in range(s)] for i in range(s)]
    even = [[keep * (i == j) for j in range(len(pairs))] for i in range(len(pairs))]
    odd = [row[:] for row in even]
    for i in range(s):
        for z, p in enumerate(b[i]):
            one[i][z] += p0 * p / 2
        for w, p in enumerate(b[s - 1 - i]):
            one[i][i + w] += p0 * p / 2
    for (i, j), k in pairs.items():
        above, between, below = b[i], b[j - i - 1], b[s - 1 - j]
        ev, od = even[k], odd[k]
        for u, pu in enumerate(between):            # heads between the two places
            pu *= p0 / 4
            for z, pz in enumerate(above):          # heads above: both cards from the top
                c = pairs[z, z + 1 + u]
                ev[c] += pu * pz
                od[c] += pu * pz
            for w, pw in enumerate(below):          # heads below: both from the bottom
                c = pairs[i + u + w, j + w]
                ev[c] += pu * pw
                od[c] += pu * pw
                for z, pz in enumerate(above):      # tails, then heads: the pair turns over
                    c = pairs[z + u, i + 1 + u + w]
                    ev[c] += pu * pz * pw
                    od[c] -= pu * pz * pw
        for z, pz in enumerate(above):              # heads, then tails
            for w, pw in enumerate(below):
                c = pairs[z, j + w]
                ev[c] += p0 / 4 * pz * pw
                od[c] += p0 / 4 * pz * pw
    return one, even, odd


class Resting:
    """Bounds for one pile of ``s`` cards and ``b`` <= 2 resting ones.

    Kernels go from places to cards, so the LAST phase of a plan is the first factor: the
    public methods take passes in the order they are done, the cached helpers reversed.
    """

    def __init__(self, s: int, b: int, fault: F = F(0)):
        assert b in (1, 2) and 2 * b <= s
        self.s, self.b, self.n, self.fault = s, b, s + b, fault
        n = self.n
        self.swap = [*range(s - b), *range(s, n), *range(s - b, s)]     # where place i looks
        self.pairs = list(combinations(range(n), 2))
        index = {p: k for k, p in enumerate(self.pairs)}
        self.inside = [index[p] for p in combinations(range(s), 2)]
        self.across = [[index[i, r] for i in range(s)] for r in range(s, n)]
        moved = [(self.swap[i], self.swap[j]) for i, j in self.pairs]
        self.moved = [(index[min(p), max(p)], 1 if p[0] < p[1] else -1) for p in moved]
        kernels = one_pass(s, fault)
        # by direction: transposed (functions of the cards' places) or not
        self.kernels = {t: [list(zip(*m)) if t else m for m in kernels] for t in (0, 1)}
        self.vectors = []                                       # (dimension, sign, unit vector)
        if b == 2:
            even = [-2 / (s - 1) if j < s else 1.0 if i < s else -float(s) for i, j in self.pairs]
            odd = [0.0 if j < s else float(s) if i >= s else 1.0 if j == s else -1.0
                   for i, j in self.pairs]
            for dim, sign, v in ((n * (n - 3) // 2, 1, even), ((n - 1) * (n - 2) // 2, -1, odd)):
                size = sqrt(_dot(v, v))
                self.vectors.append((dim, sign, tuple(x / size for x in v)))
        self.error = lru_cache(maxsize=None)(lambda r: (
            float(pile_moments(s, r, fault)[0]), float(operator_error(s, r, fault)) ** 2))
        self.high = lru_cache(maxsize=None)(self._high)
        self.riffled = lru_cache(maxsize=None)(self._riffled)
        self.head = lru_cache(maxsize=None)(self._head)
        self.tail = lru_cache(maxsize=None)(self._tail)
        self.first = lru_cache(maxsize=4096)(self._first)
        self.power = lru_cache(maxsize=None)(self._power)

    # degree 1 ------------------------------------------------------------------------------
    def _power(self, r):
        """Columns of the one-card kernel of a phase of r passes."""
        s, n = self.s, self.n
        if r == 0:
            return [tuple(float(i == j) for j in range(n)) for i in range(n)]
        cols = [_apply(self.kernels[0][0], c[:s]) + list(c[s:]) for c in self.power(r - 1)]
        return [tuple(c) for c in cols]

    def _first(self, passes):
        """Rows of the one-card kernel of the plan so far."""
        if len(passes) == 1:
            return list(zip(*self.power(passes[0])))
        cols = self.power(passes[-1])
        return [tuple(_dot(row, c) for c in cols)
                for row in ([r[i] for i in self.swap] for r in self.first(passes[:-1]))]

    def degree_one(self, passes) -> float:
        n = self.n
        return (n - 1) * sum((x - 1 / n) ** 2 for row in self.first(tuple(passes)[::-1]) for x in row)

    # degree 2 ------------------------------------------------------------------------------
    def _riffled(self, x, sign, transposed, r):
        if r == 0:
            return x
        x = self.riffled(x, sign, transposed, r - 1)
        one, even, odd = self.kernels[transposed]
        out = list(x)
        for places, m in ((self.inside, even if sign > 0 else odd), *((a, one) for a in self.across)):
            for k, v in zip(places, _apply(m, [x[k] for k in places])):
                out[k] = v
        return tuple(out)

    def _routed(self, x, sign):
        return tuple(x[k] * (1 if turn > 0 else sign) for k, turn in self.moved)

    def _head(self, which, passes):
        """A_0 T ... A_{k-1} T v, for passes = r_0 ... r_{k-1}."""
        _, sign, x = self.vectors[which]
        for r in reversed(passes):
            x = self.riffled(self._routed(x, sign), sign, 0, r)
        return sqrt(_dot(x, x))

    def _tail(self, which, passes):
        """v T E_{k+1} ... T E_R, for passes = r_{k+1} ... r_R."""
        _, sign, v = self.vectors[which]
        x = v
        for r in passes:
            x = self.riffled(self._routed(x, sign), sign, 1, r)
            c = _dot(x, v)
            x = tuple(a - c * b for a, b in zip(x, v))
        return sqrt(_dot(x, x))

    def degree_two(self, passes) -> float:
        """L2 norm of what e contributes to degree 2."""
        passes = tuple(passes)[::-1]
        return sqrt(sum(
            dim * sum(self.head(w, passes[:k]) * self.tail(w, passes[k + 1:])
                      for k in range(len(passes))) ** 2
            for w, (dim, _, _) in enumerate(self.vectors)))

    # every phase contributes its error -------------------------------------------------------
    def _high(self, passes):
        """Squared L2 norm of E_0 T E_1 ... T E_R; the order of the passes does not matter."""
        chi, norm = zip(*map(self.error, passes))
        return math.perm(self.n, self.b) * min(
            chi[i] * math.prod(norm[:i] + norm[i + 1:]) for i in range(len(passes)))

    def rounding(self, passes) -> float:
        """Bound on the error that the doubles make in :meth:`tv`.

        An entry of a one-pass kernel is a sum of at most ((s+1)/3)^3 + s^2 terms; for odd functions the
        error is relative to the even kernel.  Applying it adds at most s^2/2 terms.  The kernels without
        signs are doubly stochastic, so they do not lengthen vectors: a pass over a unit vector is off by at
        most the relative error, and a whole word by ``word``.  The rest counts the factors n of the
        dimensions: at most n * word for degree 1, and 3 n word per phase for degree 2.
        """
        s, n = self.s, self.n
        word = 1.01 * UNIT * (sum(passes) * (((s + 1) / 3) ** 3 + 3 * s * s) + 10 * n * n * len(passes))
        return 2 * n * len(passes) * word

    def quick(self, passes) -> float:
        """The TV bound without degree two: a lower bound for :meth:`tv`."""
        return sqrt(self.degree_one(passes) + self.high(tuple(sorted(passes)))) / 2

    def tv(self, passes) -> float:
        passes = tuple(passes)
        rest = self.degree_two(passes) + sqrt(self.high(tuple(sorted(passes))))
        return sqrt(self.degree_one(passes) + rest ** 2) / 2 * (1 + 1e-12) + self.rounding(passes)


def _splits(total, phases, low):
    """Passes per phase to try: ends within one of each other, the inner phases equal up to one
    and no shorter than the ends.  Only a search heuristic."""
    inner = phases - 2
    for a in range(low, total // 2 + 1):
        for z in (a, a + 1):
            if not inner:
                if a + z == total:
                    yield a, z
                continue
            q, extra = divmod(total - a - z, inner)
            if q >= z:
                for longer in combinations(range(inner), extra):
                    yield (a, *(q + (i in longer) for i in range(inner)), z)


def plan_resting(profile, n: int, eps: F, *, fault: F = F(0), below=None, R_max: int = 6):
    """Cheapest certified plan (cost, tv_upper, actions, notes) of this family that costs less
    than ``below``, or None."""
    s = profile.max_riffle_cards
    b = n - s
    if b not in (1, 2) or s < 9:
        return None
    bound = Resting(s, b, fault)
    table = ((s - b, b), (b, 0))
    limit = float(eps) * (1 - 1e-6)
    low = next(r for r in range(1, 99) if operator_error(s, r, fault) < F(1, 4))
    best = None

    def script(passes):
        acts = list(_setup_cut_actions((s, b)))
        for j, r in enumerate(passes):
            acts += [Action("route_fixed", (table,))] * (j > 0) + [Action("riffle", (0, r))]
        acts += _final_stack_actions(2)
        return interpret(profile, acts, n, model="ideal").total_seconds, acts

    for R in range(1, R_max + 1):
        for total in range(low * (R + 1), 40 * (R + 1)):
            try:
                cost, _ = script((total - low * R, *[low] * R))
            except PlanError:
                break
            if below is not None and cost >= below:
                break
            good = [p for p in _splits(total, R + 1, low)
                    if bound.high(tuple(sorted(p))) <= 4 * limit ** 2]
            good = sorted((q, p) for p in good for q in [bound.quick(p)] if q <= limit)
            found = next((p for _, p in good[:5] if bound.tv(p) <= limit), None)
            if found:
                tv = F(bound.tv(found))
                below, acts = script(found)
                best = below, tv, tuple(acts), (
                    f"resting cards certificate, by degree: piles=1x{s}+1x{b}, routes={'F' * R}, "
                    f"passes/phase={list(found)}; TV<={float(tv) * (1 + 1e-5):.4e} <= eps; "
                    + (f"riffles fail with probability {fault}; " if fault else "")
                    + "paper proof + Python in doubles, rounding proved "
                    "(experiments/human_shuffle/resting.py), Lean pending — NOT machine-checked",)
                break
    return best
