"""Exact minimum-time search over the physical grammar (H1).

Dijkstra over states ``(layout, entire exact law)`` with strictly positive
rational action costs.  Soundness notes (per the goal and scaffold §C):

* Two states are identified only when their layouts AND full rational laws
  are literally equal; equal TV alone is NOT an equivalence.  The law is
  carried in shared-denominator INTEGER form ``(bits, ((perm, mass), ...))``
  with every mass an integer multiple of ``2**-bits``; states are
  canonicalized by dividing out the gcd of all masses (always a power of
  two), so two equal distributions reached with different bit counts share
  one key.  Canonicalization only merges literally equal distributions.
* With positive costs, Dijkstra pops states in nondecreasing cost; the first
  popped feasible single-stack state is optimal among all states of cost
  <= its cost, and a caller-supplied ``limit`` bounds the explored domain:
  every script of cost <= limit is decided.  With incumbent U and minimum
  positive action cost c_min, exploring strictly below U decides optimality
  (equality at the incumbent is acceptable).
* The stochastic primitive is the literal forward binary GSR word semantics
  in :mod:`~.tv` — validated against the reference module and the supplied
  tiny controls, not against this implementation alone.  Each pass on an
  ``s``-card pile consumes exactly ``s`` fair bits, which the admissible
  bit-deficit prune exploits (see below).

Admissible pruning (``prune=True``, requires a ``limit``):

* **Bit deficit** — a feasible final law needs ``bits >= B_min``, the first
  granularity where the dyadic bound ``r(M-r)/(M D)`` drops to eps
  (:func:`~.bounds.dyadic_first_bad_bits`).  Each future pass adds at most
  ``cap`` bits and costs at least ``p_min`` (or ``min cost/size`` per bit),
  so a state whose cost plus that cost-to-go exceeds the limit cannot
  complete feasibly.
* **Support growth** — a feasible final law misses at most ``floor(2 eps M)``
  outcomes (each missing outcome alone forces TV >= 1/(2M)); each future
  pass multiplies support by at most ``G`` = the largest noise table, and at
  most ``floor((limit - cost)/p_min)`` passes fit in the horizon.  States
  that cannot reach the support threshold are pruned.

Both prunes only remove states with NO feasible completion within the
horizon, so the first feasible pop — cost, TV, and optimality argument —
are unchanged; ``prune=False`` runs the same search without them (used in
the regression tests).

Grammar (v1): ``cut`` (any pile, any position), ``riffle`` (any pile of size
2..min(M, N)), ``stack`` (adjacent piles), ``move``/swap (adjacent piles,
opt-in via ``allow_swap``).  ``move`` reorders two adjacent piles WITHOUT
touching card order inside them, which on the flat deck is the fixed
position permutation exchanging the two adjacent spans.
"""
from __future__ import annotations

import sys
import time
from fractions import Fraction
from functools import lru_cache
from heapq import heappop, heappush
from itertools import count
from math import factorial, gcd
from typing import Dict, List, Optional, Tuple

from .bounds import dyadic_first_bad_bits
from .profile import HumanProfile, ProfileError
from .tv import forward_noise, point_mass, riffle_step, tv

# Integer-mass law: (bits, entries) with entries a tuple of (perm, mass)
# pairs sorted by perm; the integer masses sum to 2**bits and the pair is
# gcd-canonical (masses share no common factor).
IntLaw = Tuple[int, Tuple[Tuple[Tuple[int, ...], int], ...]]
State = Tuple[Tuple[Tuple[int, ...], ...], IntLaw]
Path = Tuple[Tuple[str, Tuple[int, ...]], ...]


def _apply_pile_swap(deck: Tuple[int, ...], start: int, s: int, t: int):
    """Position permutation exchanging adjacent spans of sizes s, t."""
    return (deck[:start] + deck[start + s:start + s + t]
            + deck[start:start + s] + deck[start + s + t:])


@lru_cache(maxsize=None)
def noise_counts(s: int) -> Tuple[Tuple[Tuple[int, ...], int], ...]:
    """``tv.forward_noise(s)`` masses as integer counts out of ``2**s``."""
    return tuple((p, int(w * (1 << s))) for p, w in forward_noise(s))


@lru_cache(maxsize=None)
def _pile_transitions(s: int) -> Tuple[Tuple[object, int], ...]:
    """Cached (position-selector, integer count) pairs for one GSR pass.

    The selector maps a pile segment tuple to its shuffled image; it is a
    ``keygetter``-style closure built once per pile size, so a search step
    is pure tuple arithmetic with no re-derivation of the word semantics.
    """
    out = []
    for perm, v in noise_counts(s):
        if len(perm) == 1:
            i = perm[0]
            sel = lambda seg, _i=i: (seg[_i],)  # noqa: E731
        else:
            def sel(seg, _perm=perm):  # noqa: E301
                return tuple(seg[i] for i in _perm)
        out.append((sel, v))
    return tuple(out)


def _canonical(entries: Tuple[Tuple[Tuple[int, ...], int], ...],
               bits: int) -> IntLaw:
    """Divide out the gcd of all masses (a power of two) from a law."""
    g = 0
    for _, k in entries:
        g = gcd(g, k)
    if g > 1:
        v = g.bit_length() - 1
        assert (1 << v) == g, "mass sums are powers of two, so is the gcd"
        return (bits - v, tuple((p, k >> v) for p, k in entries))
    return (bits, entries)


def _riffle_step(entries: Tuple[Tuple[Tuple[int, ...], int], ...],
                 bits: int, start: int, s: int) -> IntLaw:
    """One forward binary GSR pass on positions [start, start+s), integer."""
    trans = _pile_transitions(s)
    out: Dict[Tuple[int, ...], int] = {}
    for deck, k in entries:
        prefix = deck[:start]
        seg = deck[start:start + s]
        suffix = deck[start + s:]
        for sel, v in trans:
            key = prefix + sel(seg) + suffix
            out[key] = out.get(key, 0) + k * v
    return _canonical(tuple(sorted(out.items())), bits + s)


def _relabel_piles(entries: Tuple[Tuple[Tuple[int, ...], int], ...],
                   bits: int, deck_map) -> IntLaw:
    """Apply an injective deck-position map to every law entry."""
    out: Dict[Tuple[int, ...], int] = {}
    for deck, k in entries:
        out[deck_map(deck)] = k
    return _canonical(tuple(sorted(out.items())), bits)


def _tv_deviation(entries: Tuple[Tuple[Tuple[int, ...], int], ...],
                  bits: int, M: int) -> int:
    """Integer numerator: ``2 * D * M * TV = dev`` for D = 2**bits.

    ``TV = (sum_p |M k_p - D| + (M - |supp|) D) / (2 D M)`` with all
    integer masses ``k_p`` — no rational arithmetic anywhere.
    """
    D = 1 << bits
    dev = 0
    for _, k in entries:
        d = M * k - D
        dev += d if d >= 0 else -d
    return dev + (M - len(entries)) * D


def exact_single_pile_min_passes(n: int, eps: Fraction,
                                 max_passes: int = 64
                                 ) -> Optional[Tuple[int, Fraction]]:
    """Minimal count of whole-deck forward-GSR passes with exact TV <= eps.

    Starts from the point-mass law on ``n`` cards and applies ``t``
    consecutive one-pass riffles over the whole deck (``tv.riffle_step``,
    the literal forward binary GSR), returning ``(t, tv_value)`` at the
    first ``t`` whose EXACT full-deck TV is ``<= eps``; ``None`` when no
    ``t <= max_passes`` qualifies.  This is the exact-certified
    single-pile incumbent path: the count is a pass count, and pricing is
    the caller's job (``t`` passes at the profile's per-pass riffle price).
    Ideal model only.
    """
    if n < 2:
        raise ValueError("deck size must be >= 2")
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if max_passes < 1:
        raise ValueError("max_passes must be >= 1")
    law = point_mass(tuple(range(n)))
    for t in range(1, max_passes + 1):
        law = riffle_step(law, 0, n)
        value = tv(law, n)
        if value <= eps:
            return t, value
    return None


def exact_min_time(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    *,
    allow_swap: bool = False,
    limit: Optional[Fraction] = None,
    riffle_max: Optional[int] = None,
    prune: bool = True,
    progress: Optional[float] = None,
) -> Optional[Tuple[Fraction, Path, Fraction]]:
    """Exact optimum of the declared grammar, or None within ``limit``.

    Returns ``(cost, path, tv)`` for the first feasible state popped, or
    ``None`` when no feasible state exists within ``limit`` (None means
    "no plan within the searched domain", NOT global infeasibility unless
    the domain was unbounded by an incumbent-based argument).

    ``prune`` enables the admissible horizon prunes (sound: they remove
    only states with no feasible completion within ``limit``).
    ``progress`` (seconds) prints elapsed/pops/heap progress lines to
    stderr at that cadence plus a closing summary; default None is quiet.

    Raises ProfileError/ValueError on an unusable grammar (zero/missing
    costs for enabled actions, cap < 2 with no riffles, ...).
    """
    if n < 1:
        raise ValueError("deck size must be >= 1")
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    cap = riffle_max if riffle_max is not None else profile.max_riffle_cards
    cap = min(cap, n)
    if limit is not None and limit < 0:
        raise ValueError("limit must be nonnegative")

    has_cut = profile.has_cost("cut")
    has_riffle = profile.has_cost("riffle")
    has_stack = profile.has_cost("stack")
    has_move = allow_swap and profile.has_cost("move_chunk")
    if not (has_cut or has_riffle or has_stack or has_move):
        raise ProfileError("grammar has no priced actions; cannot plan")

    M = factorial(n)
    en, ed = eps.numerator, eps.denominator

    cost_memo: Dict[Tuple, Fraction] = {}

    def pcost(op: str, **kw) -> Fraction:
        key = (op, tuple(sorted(kw.items())))
        c = cost_memo.get(key)
        if c is None:
            c = profile.cost(op, **kw)
            cost_memo[key] = c
        return c

    # -- admissible-pruning parameters (horizon-bounded searches only) ------
    horizon = prune and limit is not None
    b_min = 0
    p_min: Optional[Fraction] = None
    min_bit: Optional[Fraction] = None
    g_max = 0
    need_support = 0
    if horizon and has_riffle and cap >= 2:
        sizes = range(2, cap + 1)
        p_min = min(pcost("riffle", s=s) for s in sizes)
        min_bit = min(pcost("riffle", s=s) / s for s in sizes)
        try:
            b_min = dyadic_first_bad_bits(M, eps)
        except OverflowError:
            b_min = 0
        # support threshold: missing m outcomes force TV >= m/(2M), so a
        # feasible final law misses at most floor(2 eps M) outcomes.
        need_support = M - (2 * en * M) // ed
        g_max = max(len(noise_counts(s)) for s in sizes)
        if g_max <= 1 or need_support <= 1:
            need_support = 0  # threshold never binds

    def admissible(nb: int, nsupp: int, ncost: Fraction) -> bool:
        """True unless the state provably has no feasible completion <= limit."""
        assert limit is not None
        if b_min > 0 and nb < b_min:
            q = b_min - nb
            c2g = -(-q // cap) * p_min          # whole passes, cheapest price
            bit2g = q * min_bit                  # per-bit cheapest price
            if ncost + (bit2g if bit2g > c2g else c2g) > limit:
                return False
        if need_support > 0 and nsupp < need_support:
            kmax = (limit - ncost) // p_min      # passes fitting in horizon
            if kmax < 0:
                return False
            if kmax >= need_support.bit_length() + 1:
                pass  # >= 1 doubling per pass overshoots any threshold
            else:
                x = nsupp
                for _ in range(int(kmax)):
                    x *= g_max
                    if x >= need_support:
                        break
                else:
                    return False
                if x < need_support:
                    return False
        return True

    t0 = time.monotonic()
    last_report = t0
    pops = 0

    def report(forced: bool = False) -> None:
        nonlocal last_report
        now = time.monotonic()
        if not forced and now - last_report < progress:
            return
        print(f"[oracle n={n} eps={eps}] pops={pops} heap={len(heap)} "
              f"states={len(best)} elapsed={now - t0:.1f}s",
              file=sys.stderr, flush=True)
        last_report = now

    initial: State = ((tuple(range(n)),), (0, ((tuple(range(n)), 1),)))
    counter = count()
    heap: List = [(Fraction(0), next(counter), initial, ())]
    best: Dict[State, Fraction] = {initial: Fraction(0)}

    if horizon and not admissible(0, 1, Fraction(0)):
        # Even the start cannot complete feasibly within the horizon.
        if progress is not None:
            report(forced=True)
        return None

    while heap:
        cost, _, state, path = heappop(heap)
        if best[state] != cost:
            continue
        pops += 1
        if progress is not None and pops % 65536 == 0:
            report()
        layout, (bits, entries) = state
        if len(layout) == 1 and len(layout[0]) == n:
            dev = _tv_deviation(entries, bits, M)
            if ed * dev <= 2 * en * (1 << bits) * M:
                # A single ordered stack in ANY card order is a legal final
                # state; TV is measured to uniform on S_n.
                if progress is not None:
                    report(forced=True)
                return cost, path, Fraction(dev, 2 * (1 << bits) * M)
        if limit is not None and cost > limit:
            # Dijkstra: everything remaining costs >= cost > limit.
            if progress is not None:
                report(forced=True)
            return None

        def push(new_layout, new_law: IntLaw, action_cost: Fraction, op):
            new_cost = cost + action_cost
            if limit is not None and new_cost > limit:
                return
            if horizon and not admissible(new_law[0], len(new_law[1]),
                                          new_cost):
                return
            key: State = (new_layout, new_law)
            if key not in best or new_cost < best[key]:
                best[key] = new_cost
                heappush(heap, (new_cost, next(counter), key, path + (op,)))

        start = 0
        for i, pile in enumerate(layout):
            s = len(pile)
            # cut(pile, k) — deterministic; the law is untouched.
            if has_cut:
                for k in range(1, s):
                    new_layout = layout[:i] + (pile[:k], pile[k:]) + layout[i + 1:]
                    push(new_layout, (bits, entries), pcost("cut", s=s, k=k),
                         ("cut", (i, k)))
            # riffle(pile) — one charged GSR pass; consumes s fair bits.
            if has_riffle and 2 <= s <= cap:
                push(layout, _riffle_step(entries, bits, start, s),
                     pcost("riffle", s=s), ("riffle", (i, 1)))
            if i + 1 < len(layout):
                t = len(layout[i + 1])
                # stack(adjacent i, i+1) — deterministic.
                if has_stack:
                    merged = layout[:i] + (pile + layout[i + 1],) + layout[i + 2:]
                    push(merged, (bits, entries), pcost("stack", s=s, t=t),
                         ("stack", (i,)))
                # move/swap: reorder the two adjacent piles (injective).
                if has_move:
                    push(layout[:i] + (layout[i + 1], pile) + layout[i + 2:],
                         _relabel_piles(entries, bits,
                                        lambda d, _st=start, _s=s, _t=t:
                                        _apply_pile_swap(d, _st, _s, _t)),
                         pcost("move_chunk", s=t), ("swap", (i,)))
            start += s

    if progress is not None:
        report(forced=True)
    return None


def exclusion_certificate(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    incumbent_cost: Fraction,
    *,
    allow_swap: bool = False,
    riffle_max: Optional[int] = None,
) -> Tuple[bool, Optional[Fraction]]:
    """Search the open domain ``cost < incumbent_cost`` for a feasible plan.

    Returns ``(found, witness)``.  ``found == False`` certifies that every
    legal script of cost strictly below ``incumbent_cost`` is infeasible in
    the declared grammar/model (a genuine exclusion, given the Dijkstra
    soundness notes above).  ``found == True`` returns a strictly cheaper
    feasible plan, so the incumbent is not optimal.
    """
    # Dijkstra pops states in nondecreasing cost and the first feasible pop
    # is the global minimum, so: witness cost >= incumbent (or nothing
    # feasible within the horizon) certifies that NO legal script of cost
    # strictly below the incumbent is feasible.
    witness = exact_min_time(profile, n, eps, allow_swap=allow_swap,
                             limit=incumbent_cost, riffle_max=riffle_max)
    if witness is None or witness[0] >= incumbent_cost:
        return False, None
    return True, witness