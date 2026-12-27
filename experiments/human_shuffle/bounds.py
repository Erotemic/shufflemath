"""Scalable exclusion / lower-bound tools (H3).

Every *sound* bound here is exact rational or integer arithmetic and applies
to the ``ideal`` model (GSR-only randomness; deterministic actions
multiplied by exactly one support element).  The randomized-count model
injects genuine randomness through sampled counts, so the support
multipliers do NOT apply there — those certificates are the chi-square
bounds in :mod:`.routing` instead.  Bounds from the two models are never
mixed.

Contents
--------
* :func:`support_riffle_lower` — minimum number of riffles (count only).
* :func:`budget_support_lower` — relaxed knapsack in integer time ticks.
* :func:`profile_time_lower_bound` — the knapsack generalization to an
  actual profile's exact rational costs, converted back to seconds.
* :func:`charged_cuts_time_lower_bound` — the bound in use: passes that
  separate neighbours (:func:`pass_gaps_needed`) or reach enough orders,
  plus the mandatory cuts of :func:`min_cuts` (ideal model, exact rational;
  the sharp two-cut bound and the fifth cut are outside Lean).
* :func:`dyadic_granularity_lower_bound` / :func:`dyadic_first_bad_bits` /
  :func:`dyadic_pass_exclusion` — exact dyadic-granularity TV bound
  ``r(m-r)/(mD)`` for ``1/D``-multiple laws and the time exclusion it
  induces for pass-bounded ideal-model plans.
* :func:`entropy_deficit_bits` / :func:`entropy_seconds_lower_bound` —
  auxiliary (information-theoretic) estimates with explicit error margins;
  NOT used as the sole basis of any exclusion claim.
* :func:`tv_interval` — exact interval form of full-deck TV for sparse laws.
"""
from __future__ import annotations

import math
from fractions import Fraction
from functools import lru_cache
from math import factorial, lcm
from typing import Dict, List, Optional, Sequence, Tuple

from . import clumpy
from .cut_obstructions import allocation_cuts, four_cut_tv_floor, three_cut_tv_floor, two_cut_pass_floor
from .faulty import fewest_passes
from .probability import gsr_weights
from .profile import HumanProfile, ProfileError
from .tv import Law

# ---------------------------------------------------------------------------
# Support bounds (ideal model only; exact)
# ---------------------------------------------------------------------------

def riffle_support(s: int) -> int:
    """Number of distinct interleavings of a one-pass GSR on ``s`` cards."""
    return 2 ** s - s


def coin_passes(outcomes: int, size: int, eps: Fraction) -> int:
    """Passes needed to reach a (1 - eps) share of equiprobable outcomes.

    A GSR pass uses at most size binary choices. This weaker support bound
    is also available in Lean for the whole deck (known_support). It applies
    to projections with a uniform reference, such as ordered draws.
    """
    if outcomes < 1 or size < 1 or not 0 <= eps <= 1:
        raise ValueError("need positive outcome count, positive size and 0 <= epsilon <= 1")
    required = math.ceil((1 - Fraction(eps)) * outcomes)
    bits = (required - 1).bit_length() if required > 1 else 0
    return (bits + size - 1) // size


def support_riffle_lower(n: int, cap: int, eps: Fraction) -> Optional[int]:
    """Minimum riffle COUNT for TV <= eps in the ideal model, or None.

    A riffle on ``s`` cards has support ``2**s - s``; no deterministic
    action increases support.  If the product of supports over any legal
    script stays below ``(1-eps) * n!`` then TV > eps for that script.
    Returns the minimum count of riffles needed (each at most ``cap``
    cards).  ``None`` means even the largest legal riffle cannot reach the
    threshold (``cap < 2`` or per-pass support too small).  NOT applicable
    to the randomized-count model.
    """
    if eps >= 1:
        return 0
    target = (1 - eps) * factorial(n)
    if target <= 1:
        return 0
    s_max = min(n, cap)
    if s_max < 2:
        return None
    support = riffle_support(s_max)
    current = 1
    r = 0
    while current < target:
        current *= support
        r += 1
        if r > 10 ** 6:
            return None
    return r


@lru_cache(maxsize=512)
def interaction_tv_floor(n: int, cap: int, passes: int, batches: Optional[int] = None) -> Fraction:
    """Full TV floor for fixed GSR scripts, accounting for collisions between noise histories.

    A batch is all passes on a pile between its creation and destruction;
    work on other piles commutes. If there are at most 'batches' of them,
    merge the longest guaranteed run into one permutation. Remaining passes
    are treated separately. See 2026-12-27-interactions.md.
    """
    if min(n, cap) < 1 or passes < 0 or (batches is not None and batches < 1):
        raise ValueError("need positive deck, capacity and batch limit, and nonnegative passes")

    s, target = min(n, cap), factorial(n)
    if not passes or s == 1:
        return 1 - Fraction(1, target)
    longest = (passes + batches - 1) // batches if batches else 1
    # Each atom is counted in units of 1 / (2 ** (s * passes)).
    # A single pass has one identity of weight s+1 and all other atoms of weight one.
    if longest == 1:
        singles, blocks = passes, [(1, 1)]
    else:
        singles = passes - longest
        blocks = [(w, mult) for mult, w in gsr_weights(s, longest) if w]
    denominator = 1 << (s * passes)
    ordinary = riffle_support(s) - 1
    count, weight, overlap = ordinary ** singles, 1, 0
    for j in range(singles + 1):
        overlap += count * sum(mult * min(denominator, target * weight * w) for w, mult in blocks)
        if j < singles:
            count = count * (singles - j) // (ordinary * (j + 1))
            weight *= s + 1
    return 1 - Fraction(overlap, target * denominator)


@lru_cache(maxsize=256)
def interaction_passes(n: int, cap: int, eps: Fraction, batches: Optional[int] = None) -> Optional[int]:
    """Fewest passes not excluded by the clipped noise masses. Fixed independent GSR only."""
    if min(n, cap) < 2 or not 0 < eps < 1:
        raise ValueError("need n, cap >= 2 and 0 < epsilon < 1")
    if batches == 1 and cap < n and eps < 1 - Fraction(factorial(cap), factorial(n)):
        return None
    lo = coin_passes(factorial(n), min(n, cap), eps)
    hi = lo
    while interaction_tv_floor(n, cap, hi, batches) > eps:
        lo, hi = hi + 1, 2 * hi
    while lo < hi:
        mid = (lo + hi) // 2
        if interaction_tv_floor(n, cap, mid, batches) > eps:
            lo = mid + 1
        else:
            hi = mid
    return lo


def budget_support_lower(n: int, eps: Fraction,
                         action_types: Sequence[Tuple[int, int]]) -> Optional[int]:
    """Exact relaxed knapsack lower bound in integer time ticks.

    ``action_types`` pairs ``(positive integer tick cost, support
    multiplier)``.  Physical legality, layout, and final handling are
    ignored; every stochastic operation of the declared grammar must be
    included.  Returns the minimum tick budget that can reach the support
    threshold ``(1-eps) * n!`` — a valid lower bound on the tick cost of
    any feasible plan.  ``None`` means the relaxation itself can never meet
    the threshold.  Ideal model only.
    """
    assert all(isinstance(c, int) and c > 0 and isinstance(s, int) and s >= 1
               for c, s in action_types)
    target = (1 - eps) * factorial(n)
    if target <= 1:
        return 0
    if not any(support > 1 for _, support in action_types):
        return None
    dp = [1]
    cap = factorial(n)
    while dp[-1] < target:
        t = len(dp)
        best = dp[-1]
        for c, support in action_types:
            if c <= t:
                cand = dp[t - c] * support
                if cand > best:
                    best = cand
        dp.append(min(cap, best))
        if len(dp) > 10 ** 7:
            raise OverflowError("knapsack horizon exceeded; widen eps or cap")
    return len(dp) - 1


# ---------------------------------------------------------------------------
# Profile-priced knapsack (ideal model; exact)
# ---------------------------------------------------------------------------

def profile_action_tick_costs(
    profile: HumanProfile, n: int, cap: int,
) -> Tuple[List[Tuple[int, int]], Fraction]:
    """Exact integer tick costs of every legal riffle, plus the tick unit.

    The tick unit is ``1 / L`` where ``L`` is the lcm of the denominators
    of all legal action costs of the profile (riffles at every legal pile
    size, plus the deterministic actions at their legal sizes — they carry
    support multiplier 1 and only consume time).  Riffle ``(tick cost,
    support) = (cost(s) * L, 2**s - s)``.
    """
    cap = min(cap, n)
    denominators = []
    # Riffle costs at every legal size.
    for s in range(2, cap + 1):
        if profile.has_cost("riffle"):
            denominators.append(profile.cost("riffle", s=s).denominator)
    # Deterministic action costs (support 1; they can only consume time).
    legal_sizes = list(range(1, n + 1))
    for op in ("cut", "stack", "move_chunk"):
        if not profile.has_cost(op):
            continue
        for s in legal_sizes:
            if op == "cut":
                for k in (1, s - 1):
                    if 1 <= k < s:
                        denominators.append(
                            profile.cost("cut", s=s, k=k).denominator)
            elif op == "stack":
                for t in (1, s):
                    denominators.append(
                        profile.cost("stack", s=s, t=t).denominator)
            else:
                denominators.append(
                    profile.cost("move_chunk", s=s).denominator)
    if not denominators:
        raise ValueError("no priced action; nothing to bound")
    unit_den = 1
    for d in denominators:
        unit_den = lcm(unit_den, d)
        if unit_den > 10 ** 15:
            raise OverflowError(
                "profile cost denominators are too varied for an exact "
                "integer-tick knapsack")
    actions: List[Tuple[int, int]] = []
    if profile.has_cost("riffle"):
        for s in range(2, cap + 1):
            actions.append((int(profile.cost("riffle", s=s) * unit_den),
                            riffle_support(s)))
    return actions, Fraction(1, unit_den)


def profile_time_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None,
) -> Optional[Tuple[Fraction, str]]:
    """Exact ideal-model time lower bound from the support knapsack.

    Returns ``(seconds_lower_bound, note)`` or ``None`` when the relaxation
    cannot certify (cap < 2, denominators too varied, threshold unreachable).
    The bound is the minimum total tick cost of any multiset of legal
    stochastic actions whose supports can reach ``(1-eps) n!`` — valid for
    EVERY plan of the ideal grammar, since deterministic actions multiply
    support by exactly 1.  NOT valid for the randomized-count model.
    """
    if eps >= 1:
        return Fraction(0), "threshold trivial"
    cap_eff = profile.max_riffle_cards if cap is None else min(cap, n)
    try:
        actions, unit = profile_action_tick_costs(profile, n, cap_eff)
    except OverflowError as exc:
        return None, f"tick conversion failed: {exc}"
    ticks = budget_support_lower(n, eps, actions)
    if ticks is None:
        return None, ("even unlimited riffles below the capacity cannot reach "
                      "(1-eps)*n! support; no ideal-model plan is feasible")
    return ticks * unit, "support knapsack (ideal model)"


# ---------------------------------------------------------------------------
# Charged-cuts adjacency lower bound (ideal model, exact)
# ---------------------------------------------------------------------------

def _uniform_neighbours(n: int, top: int) -> List[Fraction]:
    """E min(W, m) for m = 0..top; W counts the x directly followed by x + 1 in a uniform deck."""
    none = [1, 1, 1]            # orders of j cards with W = 0
    for j in range(3, n + 1):
        none.append((j - 1) * none[-1] + (j - 2) * none[-2])
    out, tail = [Fraction(0)], Fraction(1)
    for m in range(top):
        if m < n:
            tail -= Fraction(math.comb(n - 1, m) * none[n - m], factorial(n))
        out.append(out[-1] + tail)
    return out


@lru_cache(maxsize=None)
def surviving_pairs(n: int, eps: Fraction) -> List[Fraction]:
    """b[r]: TV <= eps allows at most b[r] expected survivors with r or more passes.

    A survivor is a pair x, x + 1 that no riffle and no cut has separated.  Those with
    r passes or more are at most Binomial(n - 1, 2^-r) =: N many, whatever the plan, and all
    survivors are neighbours in the final deck, so for every m

        E survivors <= E min(W, m) + E (N - m)+ <= E_uniform min(W, m) + m eps + E (N - m)+.
    """
    out = []
    uniform = _uniform_neighbours(n, min(n - 1, 40))
    for r in range(math.ceil(math.log2(n)) + 4):
        q = 2 ** r
        total = q ** (n - 1)
        best = uniform[-1] + (n - 1) * eps if n <= 41 else Fraction(n - 1, n) + (n - 1) * eps
        # integers over ``total``: P(N = m - 1), P(N >= m), E (N - m)+
        point, tail, excess = (q - 1) ** (n - 1), total, (n - 1) * total // q
        for m in range(1, n - 1):
            tail -= point
            excess -= tail
            near = uniform[m] if m < len(uniform) else Fraction(n - 1, n)
            value = near + m * eps + Fraction(excess, total)
            if value >= best and m > 2 * (n - 1) // q + 20:
                break
            best = min(best, value)
            point = point * (n - m) // (m * (q - 1)) if q > 1 else 0
        out.append(best)
    return out


@lru_cache(maxsize=None)
def _gap_tariffs(n: int, eps: Fraction) -> List[Tuple[Fraction, Fraction]]:
    """(mu, t) such that every plan with c cuts has at least mu (n - 1 - c) - t pass gaps."""
    b = surviving_pairs(n, eps)
    out = []
    for i in range(8 * len(b)):
        mu, weight, t = Fraction(i, 8), Fraction(0), Fraction(0)
        for r, most in enumerate(b):
            new = max(weight, 2 ** r * (mu - r))
            t += (new - weight) * most
            weight = new
        out.append((mu, Fraction(math.ceil(t * 2 ** 20), 2 ** 20)))
    return out


@lru_cache(maxsize=None)
def _keeping_tariffs(n: int, eps: Fraction, stay: Fraction) -> List[Tuple[Fraction, Fraction]]:
    """As :func:`_gap_tariffs`, for passes that keep each pair of neighbours together with probability
    ``stay`` = 1/x or more.  It can carry x^k (mu - k) after k of them, and at most
    1 - 1/n + (n - 1) eps pairs are left (Lean: ``Script.Plays.gaps_ge_of_keeps``)."""
    x, left = 1 / stay, Fraction(n - 1, n) + (n - 1) * eps
    if stay >= 1:
        return []
    top = math.ceil(math.log(n) / math.log(x)) + 4
    return [(mu, left * max(x ** k * (mu - k) for k in range(math.ceil(mu) + 1)))
            for mu in (Fraction(i, 8) for i in range(8 * top))]


def pass_gaps_needed(n: int, eps: Fraction, cuts: int, fault: Fraction = Fraction(0),
                     stay: Optional[Fraction] = None) -> int:
    """Least sum of (s - 1) over the passes of any plan with this many cuts and TV <= eps.

    docs/planning/proof-strategies/2026-12-24-surviving-pairs.md.  The ideal bound counts
    the passes that work, so it holds for passes that may fail, too.  With ``stay``, passes are not
    GSR riffles, but any that keep a pair of neighbours together with at least that probability.
    """
    if stay is not None:
        tariffs = _keeping_tariffs(n, eps, stay)
    else:
        tariffs = _gap_tariffs(n, eps) + (_keeping_tariffs(n, eps, (1 + fault) / 2) if fault else [])
    return max([0] + [math.ceil(mu * (n - 1 - cuts) - t) for mu, t in tariffs])


#: cap -> {cuts: deck sizes} where TV >= 2/n with that many cuts: `few_cuts.tv_lower`.
FEW_CUTS = {50: {3: range(79, 101), 4: range(99, 101)}}


def two_cut_tv_floor(n: int, cap: int) -> Fraction:
    """Full-order TV lower bound with at most two cuts and arbitrary local mixing.

    Sharp as an infimum when the deck fits in two hands. For larger decks
    relax the cap to half the deck, rounded up. See the proof and the two
    possible cut/stack orders in 2026-12-27-two-cuts.md.
    """
    if n < 1 or cap < 1:
        raise ValueError("deck and hand sizes must be positive")
    b = min(n // 2, max(0, n - cap))
    return 1 - Fraction(math.comb(n - b, b), math.comb(n, b))


def min_cuts(n: int, cap: int, eps: Fraction, fault: Optional[Fraction] = None) -> int:
    """Lower bound on cuts (equally, stacks) in any ideal-model plan with TV <= eps.

    Mixing potential (docs/planning/proof-strategies/2026-12-24-mixing-cuts.md):
    joining k separately riffled stretches in one riffle of s <= cap cards
    raises the one-card position entropy by at most s log2 k <= cap (k-1)
    bits, and each join costs a stack.  From n log2 cap (first riffles) to
    n log2 n - (1+n eps) log2(1+n eps), with at least n/cap - 1 joins left in the
    final deck (Lean: ``Script.Plays.mixing``):

        cap * S >= n log2(n/cap) + n - cap - (1+n eps) log2(1+n eps).

    The allocation support bound charges cuts before and after the
    first mixing of each packet. It applies to arbitrary local laws.
    At most two cuts leave at least :func:`two_cut_tv_floor` in TV.
    For eps <= 1/3, at least four if n >= 2 cap - 1 and cap >= 4.
    The packet count test in :func:`four_cut_tv_floor` can require five.
    ``FEW_CUTS`` also records the earlier exhaustive exclusions.  Lean: ``Script.Plays.four_cuts``, ``.two_cuts``, ``.three_cuts``;
    docs/planning/proof-strategies/2026-12-24-few-cuts.md.

    The mixing potential and cut rules hold however the piles in hand are mixed,
    so for riffles that fail, too. Lean proves ``mixing_by``, ``four_cuts_by``
    and the weaker 1/n threshold in ``three_cuts_by``.  ``FEW_CUTS``
    is not checked for that, and is left out then.
    """
    if n <= cap:
        return 0
    if eps >= 1 - Fraction(1, n):
        # A card may stay put. The two-cut support test still applies.
        if eps < two_cut_tv_floor(n, cap):
            return 3
        return int(eps < 1 - Fraction(1, factorial(n)))
    # With just one cut some fixed proper set occupies fixed places.
    least = max(2, -(-n // cap) - 1)
    if eps <= Fraction(1, 3) and n >= 2 * cap - 1 and cap >= 4:
        least = max(least, 4)
    if least < 3 and eps < two_cut_tv_floor(n, cap):
        least = 3
    least = max(least, allocation_cuts(n, cap, n, eps))
    if least < 4 and eps < three_cut_tv_floor(n, cap):
        least = 4
    if least < 5 and eps < four_cut_tv_floor(n, cap):
        least = 5
    if n * eps < 2 and not fault:
        least = max([least] + [c + 1 for c, sizes in FEW_CUTS.get(cap, {}).items() if n in sizes])
    spread = 1 + n * eps
    need = Fraction(n, cap) ** n / spread ** math.ceil(spread)
    while need > Fraction(2) ** (cap * least + cap - n):
        least += 1
    return least


def _charged_handling_price(profile: HumanProfile, n: int) -> Fraction:
    """Cheapest possible cut plus cheapest possible stack."""
    cut = min(profile.cost("cut", s=s, k=k)
              for s in range(2, n + 1) for k in {1, s // 2})
    stack = min(profile.cost("stack", s=a, t=b)
                for a in (1, n - 1) for b in (1, n - 1))
    return cut + stack


def _charged_cover_costs(profile: HumanProfile, n: int, need: int):
    """cover[b] = least riffle time whose passes have >= b gaps in total."""
    cap = min(n, profile.max_riffle_cards)
    price = {s: profile.cost("riffle", s=s) for s in range(2, cap + 1)}
    unit = lcm(*(c.denominator for c in price.values()))
    items = [(s - 1, int(c * unit)) for s, c in price.items()]
    cover = [0]
    for b in range(1, need + 1):
        cover.append(min(c + cover[max(0, b - g)] for g, c in items))
    return cover, unit


def charged_cuts_time_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, fault: Fraction = Fraction(0),
    stay: Optional[Fraction] = None,
) -> Tuple[Fraction, str]:
    """Exact ideal-model time lower bound with cuts charged.

    With ``fault`` each pass fails with that probability.  The support knapsack stays valid, because an
    ideal riffle may move nothing, so that failures lead to no new deck.

    With ``stay`` (and no ``fault``) the riffles are clumpy: the next card comes from the same packet as
    the last one with that probability, 1/2 for GSR (Lean: ``Script.Plays.clumpy_time_ge``).  Any law on
    the 2^s words of a pass has the support bound, and the cut rules of :func:`min_cuts` hold for any mixing.

    Returns ``(seconds_lower_bound, note)`` — never ``None``; the bound is
    ``0`` for a trivial threshold, no legal riffle, or a profile without cut
    and stack prices (nothing to charge).  The value is the better of

    * ``cover[need]/unit + c*kappa`` minimized over cut counts
      ``c >= c0 = min_cuts(n, cap, eps)``, where ``need`` is
      ``pass_gaps_needed(n, eps, c)`` and ``cover`` the cheapest passes with
      that many gaps, and
    * ``profile_time_lower_bound + c0*kappa`` (support knapsack + mandatory
      cuts/stacks),
    * clipped permutation masses with the cheapest pass price and the
      cut-dependent batch limit, for independent GSR only,
    * the two-cut endpoint test versus paying for a third cut and stack,
      for independent GSR only,

    where ``kappa`` is the cheapest cut plus the cheapest stack.  Every cut is
    paired with a stack (pile count), so it costs at least ``kappa``.  Proof:
    ``docs/planning/proof-strategies/2026-12-24-surviving-pairs.md``; Lean:
    ``Shufflemath/HumanTime/Marks.lean``, with a slightly larger tail.

    Cuts are explicit cuts plus those that a ``route``/``route_fixed`` action
    performs, the count that the planner's ``canonical_seconds`` charges.

    Assumption: cut and stack prices are monotone in the sizes/offset, as in
    all checked-in profiles — ``_charged_handling_price`` samples only the
    extremes.  A non-monotone profile would need the full price grid.
    NOT valid for the randomized-count model.

    If the deck fits in one hand, a plan without cuts is plain riffling, whose
    fewest passes are known exactly.  The bound is then the smaller of that
    time and of the above with at least one cut.
    """
    cap = min(n, profile.max_riffle_cards)
    if eps >= 1 - Fraction(1, n) or cap < 2:
        return Fraction(0), "threshold trivial or no riffle"
    if not (profile.has_cost("cut") and profile.has_cost("stack")):
        # The bound charges kappa = cheapest cut + cheapest stack per cut;
        # without both prices there is nothing to charge.  Sound (claims
        # nothing); the support knapsack still certifies such profiles.
        return Fraction(0), "charged bound needs cut and stack prices"
    plain = None
    if n <= cap and (stay is None or n <= clumpy.MAX_N):
        from .oracle import exact_single_pile_min_passes    # it imports this module
        found = (clumpy.fewest_passes(n, eps, stay) if stay is not None else
                 fewest_passes(n, eps, fault) if fault else exact_single_pile_min_passes(n, eps))
        plain = found and found[0] * profile.cost("riffle", s=n)
    c0 = max(min_cuts(n, cap, eps, fault or stay), 1 if plain else 0)
    kappa = _charged_handling_price(profile, n)
    cover, unit = _charged_cover_costs(profile, n, pass_gaps_needed(n, eps, c0, fault, stay))
    best, c = None, c0
    while best is None or c * kappa < best[0]:
        need = pass_gaps_needed(n, eps, c, fault, stay)
        cand = (Fraction(cover[need], unit) + c * kappa, c, need)
        best = cand if best is None else min(best, cand)
        c += 1
    out = [(best[0], f"surviving pairs: {best[1]} cuts, {best[2]} pass gaps")]
    sup = profile_time_lower_bound(profile, n, eps)
    if sup is not None and sup[0] is not None:
        out.append((sup[0] + c0 * kappa,
                    f"support knapsack + {c0} cuts/stacks"))
    best = max(out)
    if not fault and stay is None and 0 < eps < 1:
        # A fixed script with C cuts has C stacks. At most two new piles per
        # cut, one per stack. Omit the first and last deck if too large.
        price = min(profile.cost("riffle", s=s) for s in range(2, cap + 1))
        passes = interaction_passes(n, cap, eps)
        mass = passes * price + c0 * kappa
        if mass > best[0]:
            best = mass, f"clipped GSR masses + {c0} cuts/stacks"
        # Keep the two-cut and three-or-more-cut prices separate. The
        # endpoint test uses full marked-card matrices, so reserve this
        # optional refinement for moderate hands and at most two extra passes.
        if c0 == 2 and cap < n and cap <= 100:
            for extra in (2, 1):
                bound = mass + min(kappa, extra * price)
                if bound > best[0] and eps < two_cut_pass_floor(n, cap, passes + extra - 1):
                    best = bound, f"two cuts need {passes + extra} passes, more cuts need {passes}"
                    break
        # Only test batch counts when more than one pass per batch is forced.
        c = c0
        while passes > 3 * c + (1 if cap == n else -1):
            batches = 3 * c + (1 if cap == n else -1)
            grouped = interaction_passes(n, cap, eps, batches)
            if grouped == passes:
                break
            # At c or fewer cuts use the batch limit. More cuts pay extra.
            bound = min(grouped * price + c0 * kappa, passes * price + (c + 1) * kappa)
            if bound > best[0]:
                best = bound, f"clipped GSR masses with at most {batches} batches or >{c} cuts"
            c += 1
    return min(best, (plain, "plain riffling, exact")) if plain else best


# ---------------------------------------------------------------------------
# Per-card support-growth bound — REFUTED 2026-12-22, NOT a valid lower
# bound; kept only as a record of the attempted derivation.  Do not use.
# See docs/planning/reviews/2026-12-22-progress-review.md §1.
# ---------------------------------------------------------------------------

def per_card_participation_lower(n: int, cap: int,
                                 eps: Fraction) -> Optional[Tuple[int, int, int]]:
    """Combinatorial per-card bound ``(r_min, P_min, A_min)``, or None.

    *** REFUTED — this is NOT a valid lower bound. ***  The claimed
    per-card support-growth theorem below fails: support adds up over
    *branches* of the routing tree, not along a single card's path, so two
    riffle participations already spread one card's mass over
    ``cap * cap`` positions.  An explicit N=500 routing plan with 50 riffle
    actions has every card participating exactly 5 times with
    TV <= 5.2e-4, refuting ``r_min = 11`` (review §1, 2026-12-22).  The
    certified ideal-model lower bound is the deck-support knapsack
    (:func:`profile_time_lower_bound`).  Kept for the historical record
    only; do not wire into any bound.

    Original (unsound) argument: in the ideal grammar, the support of
    one fixed card's deck-position law after ``t`` riffle actions is at most
    ``1 + (cap-1)*t`` — initial support 1 (ordered deck); deterministic
    actions permute deck positions (support size invariant); a riffle on a
    pile occupying a contiguous range ``R`` with ``|R| <= cap`` has a
    full-support one-pass kernel, so mass in ``R`` spreads over all of
    ``R`` and mass outside ``R`` is untouched: new support ``(S\\R) u R``,
    growth ``<= cap-1`` per action regardless of the pass count.  TV(deck)
    <= eps forces TV(card position) <= eps (data processing), hence support
    ``>= (1-eps)*n`` (since ``TV >= 1 - |S|/n``), so every card must
    participate in at least ``r_min = ceil((ceil((1-eps)*n) - 1)/(cap-1))``
    riffle actions; total participations ``P >= n*r_min``; each action
    supplies at most ``cap``, so the riffle-action count is ``>= A_min``.
    ``None`` when ``cap < 2`` (no legal riffle).  NOT applicable to the
    randomized-count model.
    """
    if eps >= 1:
        return (0, 0, 0)
    cap_eff = min(cap, n)
    if cap_eff < 2:
        return None
    m = math.ceil((1 - eps) * n)          # integer support threshold
    if m <= 1:
        return (0, 0, 0)
    r_min = (m - 2) // (cap_eff - 1) + 1  # ceil((m-1)/(cap-1)), integers
    assert 1 + (cap_eff - 1) * r_min >= (1 - eps) * n
    assert 1 + (cap_eff - 1) * (r_min - 1) < (1 - eps) * n
    P = n * r_min
    A = -(-P // cap_eff)                  # ceil(P/cap)
    return (r_min, P, A)


def profile_per_card_time_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None,
) -> Optional[Tuple[Fraction, str]]:
    """Exact ideal-model time LB from per-card support growth + pricing.

    *** REFUTED — this is NOT a valid lower bound (2026-12-22). ***  It
    prices the participation requirement ``P >= n*r_min`` from
    :func:`per_card_participation_lower`, whose derivation is refuted by the
    explicit 50-riffle-action N=500 plan (every card participates 5 times,
    TV <= 5.2e-4).  The values it prints (330 s at N=500, 1260 s at
    N=1000, 6713/10 s at N=503) are NOT certified lower bounds; the
    certified ones are the deck-support knapsack (228 / 513 / 921/2 s).
    Kept for the historical record only; do not wire into any bound.

    Original (unsound) argument: prices the participation requirement
    ``P >= n*r_min`` as an unbounded covering knapsack over legal pile
    sizes, each action charged at least its one-pass price
    ``profile.cost("riffle", s)``: ``cover[p]`` = least riffle cost
    providing at least ``p`` participations.  Returns ``(seconds, note)``
    or ``None`` when unpriced/cap < 2.  NOT applicable to the
    randomized-count model.
    """
    if eps >= 1:
        return Fraction(0), "threshold trivial"
    cap_eff = profile.max_riffle_cards if cap is None else min(cap, n)
    part = per_card_participation_lower(n, cap_eff, eps)
    if part is None:
        return None
    _, P_min, _ = part
    if P_min == 0:
        return Fraction(0), "per-card bound trivial"
    if not profile.has_cost("riffle"):
        return None
    costs = [profile.cost("riffle", s=s) for s in range(2, cap_eff + 1)]
    cover = [Fraction(0)] * (P_min + 1)
    for p in range(1, P_min + 1):
        best = costs[0] + cover[max(0, p - 2)]
        for s, c in zip(range(3, cap_eff + 1), costs[1:]):
            cand = c + cover[max(0, p - s)]
            if cand < best:
                best = cand
        cover[p] = best
    return cover[P_min], "per-card support growth (ideal model)"


# ---------------------------------------------------------------------------
# Dyadic-granularity bounds (ideal model; exact)
# ---------------------------------------------------------------------------

def dyadic_granularity_lower_bound(m: int, D: int) -> Fraction:
    """TV lower bound for any law whose masses are multiples of ``1/D``.

    For a distribution on ``m`` outcomes written ``p_i = k_i / D`` (integer
    ``k_i >= 0``, ``sum k_i = D``) with ``r = D mod m``,

        TV(p, uniform_m) >= r (m - r) / (m D).

    Proof: with ``q = floor(D/m)``,
    ``TV = 1 - (1/D) sum_i min(k_i, D/m) = (1/D) sum_i max(0, k_i - D/m)``.
    The map ``k -> max(0, k - q - r/m)`` is convex, so
    ``sum_i max(0, k_i - D/m)`` is minimized over the integer simplex
    ``{k >= 0, sum k = D}`` by the balanced vector (``r`` entries ``q+1``,
    ``m-r`` entries ``q``), whose value is ``r (1 - r/m) = r(m-r)/m``.
    Hence ``TV >= r(m-r)/(mD)``, and the balanced vector shows tightness.
    In particular the bound is ``0`` when ``m | D`` (uniform achievable).

    Applies to every ideal-model plan whose final law consumes at most
    ``log2 D`` fair bits — e.g. literal forward binary GSR, where one pass
    on ``s`` cards consumes exactly ``s`` bits.  Ideal model only: the
    randomized-count model injects non-dyadic randomness.
    """
    if m <= 0:
        raise ValueError("m must be positive")
    if D <= 0:
        raise ValueError("D must be positive")
    r = D % m
    return Fraction(r * (m - r), m * D)


# Safety cap for the granularity scans below; unreachable for any eps
# representable as a Fraction with a sane denominator at n <= max_n.
_DYADIC_SCAN_CAP = 1 << 16


def dyadic_first_bad_bits(m: int, eps: Fraction) -> int:
    """Smallest ``B`` with ``dyadic_granularity_lower_bound(m, 2**B) <= eps``.

    Every ideal-model plan whose final law has TV ``<= eps`` consumes at
    least this many fair bits: for every ``B`` below it the granularity
    bound exceeds eps.  The scan always terminates because
    ``r(m-r)/(m 2**B) <= m/(4 2**B) <= eps`` once ``2**B >= m/(4 eps)``.
    """
    if eps >= 1:
        return 0
    en, ed = eps.numerator, eps.denominator
    B = 0
    while True:
        p = 1 << B
        r = p % m
        if r * (m - r) * ed <= en * m * p:
            return B
        B += 1
        if B > _DYADIC_SCAN_CAP:
            raise OverflowError("dyadic bit scan exceeded its safety cap")


def dyadic_pass_exclusion(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None, max_n: int = 2000,
) -> Tuple[Optional[Fraction], str]:
    """Exact ideal-model time lower bound from dyadic granularity exclusion.

    One forward-GSR pass on an ``s``-card pile consumes exactly ``s`` fair
    bits and deterministic actions consume none, so any plan of cost below
    ``(T+1) * p_min`` (``p_min`` = cheapest legal per-pass riffle price)
    contains at most ``T`` passes; its final law then has every mass an
    integer multiple of ``1/2**B`` for some ``B <= T * cap_eff``.  If the
    granularity bound ``r(m-r)/(m 2**B)`` exceeds eps for EVERY such ``B``,
    those plans are infeasible and ``(T+1) * p_min`` is a valid time lower
    bound.  Returns ``(seconds, note)`` (seconds ``None`` when this bound
    cannot certify) or ``(None, reason)``.  Ideal model only.
    """
    if eps >= 1:
        return None, "trivial threshold"
    if n > max_n:
        return None, "deck exceeds the dyadic scan size limit"
    m = factorial(n)
    if m < 2:
        return None, "deck too small for a nontrivial granularity bound"
    cap_eff = profile.max_riffle_cards if cap is None else min(cap, n)
    cap_eff = min(cap_eff, n)
    if cap_eff < 2:
        return None, "no legal riffle pile (capacity < 2)"
    try:
        p_min = min(profile.cost("riffle", s=s) for s in range(2, cap_eff + 1))
    except ProfileError:
        return None, "riffle price missing for some legal pile size"
    try:
        B_bad = dyadic_first_bad_bits(m, eps)
    except OverflowError as exc:
        return None, str(exc)
    if B_bad == 0:
        # A zero-bit (deterministic) law can already meet eps: no exclusion.
        return None, "deterministic laws can already meet eps at 0 bits"
    # excluded(T) holds iff every B <= T*cap_eff passes; the first failure
    # at B_bad limits T <= ceil(B_bad/cap_eff) - 1.
    t_max = -(-B_bad // cap_eff) - 1
    lb = (t_max + 1) * p_min
    return lb, (f"dyadic granularity exclusion (ideal model): any plan with "
                f"<= {t_max} riffle passes consumes <= {t_max * cap_eff} "
                f"fair bits, and every law with B <= {t_max * cap_eff} bits "
                f"on m = {n}! outcomes has TV >= r(m-r)/(m*2^B) > eps "
                f"(first failing granularity B = {B_bad}); so >= {t_max + 1} "
                f"passes are needed, costing >= ({t_max + 1}) * p_min")


# ---------------------------------------------------------------------------
# Information-theoretic (auxiliary, inexact; never sole exclusion basis)
# ---------------------------------------------------------------------------

def _binary_entropy(eps: float) -> float:
    if eps <= 0 or eps >= 1:
        return 0.0
    return -eps * math.log2(eps) - (1 - eps) * math.log2(1 - eps)


def entropy_deficit_bits(n: int, eps: float,
                         *, margin_bits: float = 1e-9) -> float:
    """Conservative lower estimate of the bit deficit a TV<=eps plan must pay.

    A law within TV <= eps of uniform on ``S_n`` has entropy at least
    ``log2(n!) - h(eps) - eps*log2(n!-1)`` (scaffold §F).  Deterministic
    actions inject no entropy; one riffle pass on ``s`` cards injects at
    most ``s`` bits.  This function uses floating-point logs with an
    explicit downward margin so the returned value UNDERestimates the
    deficit; it is an auxiliary diagnostic, and exclusion claims rely on
    the exact support/knapsack bounds instead.
    """
    base = math.log2(factorial(n))
    if n >= 2:
        base -= eps * math.log2(factorial(n) - 1)
    return base - _binary_entropy(eps) - margin_bits


def entropy_seconds_lower_bound(
    profile: HumanProfile, n: int, eps: Fraction, *,
    cap: Optional[int] = None, margin_bits: float = 1e-9,
) -> Optional[Tuple[float, str]]:
    """Auxiliary entropy-based time estimate (seconds), inexact.

    ``bits_per_second`` is maximized over legal riffle sizes:
    ``max_s s / cost_riffle(s)``.  Reported for diagnostics and
    cross-checks only; NOT a sound exclusion certificate by itself.
    """
    cap_eff = min(profile.max_riffle_cards if cap is None else cap, n)
    if not profile.has_cost("riffle") or cap_eff < 2:
        return None, "no riffles; entropy cannot be injected"
    bps = max(Fraction(s) / profile.cost("riffle", s=s)
              for s in range(2, cap_eff + 1))
    deficit = entropy_deficit_bits(n, float(eps), margin_bits=margin_bits)
    if deficit <= 0:
        return 0.0, "threshold trivial"
    return float(Fraction(deficit) / bps), "entropy estimate (auxiliary)"


# ---------------------------------------------------------------------------
# Exact TV interval form
# ---------------------------------------------------------------------------

def tv_interval(law: Law, n: int) -> Tuple[Fraction, Fraction]:
    """Exact ``[L, U]`` with ``L <= TV <= U`` for a sparse exact law.

    For an exactly known law this collapses to ``TV = U`` (the interval
    form exists so certificates can carry laws whose masses are known only
    within declared intervals; callers then widen ``U`` by the mass
    uncertainty separately).  ``L = sum max(v - u, 0)`` over the support.
    """
    u = Fraction(1, factorial(n))
    excess = sum((v - u for v in law.values() if v > u), Fraction(0))
    exact = (sum(abs(v - u) for v in law.values())
             + (factorial(n) - len(law)) * u) / 2
    return excess, exact
