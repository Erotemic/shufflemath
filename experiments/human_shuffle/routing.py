"""Scalable feasible routing families with exact certificates (H2).

Two families, kept strictly separate (goal §2/§3):

* **Deterministic overlap routing** (``ideal`` model).  A fixed
  transportation table :func:`balanced_overlap` regroups fixed contiguous
  chunks; all randomness is GSR riffles inside piles.  The TV certificate is
  the two-round macro coalescence bound ``TV <= min(1, (N-1)(1-q)^t)`` with
  exact rational ``q`` from :func:`finite_macro_q`.  For the size-controlled
  binary search ``q`` is rounded DOWN to 1e-6 ticks; rounding a lower bound
  down only enlarges ``(1-q)^t``, so the certified bound stays valid.

* **Randomized-count routing** (``randomized_counts`` model, opt-in).  Count
  tables are sampled from the exact multinomial-like law
  ``Pr(T=t) = (prod n_i! prod m_j!) / (N! prod t_ij!)``; the certificate is
  the exact rational chi-square product bound ``chi2 = prod_s (1+chi2_local(s,r))^2 - 1``
  with feasibility decided by the exact test ``chi2 <= 4 eps^2``.  The
  deterministic support knapsack lower bound does NOT apply to this model.

Every plan is emitted as an action list runnable through
:func:`~.actions.interpret`, so reported seconds are exactly the
interpreter's validated pricing.  The chi-square and coalescence
certificates are independent of that pricing.  Formulas follow scaffold
§D/§E and are cross-checked against ``dev/human_shuffle_planner/reference.py``
in the test suite.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import comb, floor, log, log1p
from typing import Dict, List, Optional, Sequence, Tuple

from .actions import Action, PlanError, PlanExecution, interpret
from .profile import HumanProfile, ProfileError

# ---------------------------------------------------------------------------
# Size / table helpers
# ---------------------------------------------------------------------------

def balanced_sizes(n: int, cap: int) -> Tuple[int, ...]:
    """Near-balanced pile sizes using the fewest piles that fit ``cap``."""
    if n < 1 or cap < 1:
        raise ValueError("n and cap must be >= 1")
    p = (n + cap - 1) // cap
    return balanced_sizes_p(n, p)


def balanced_sizes_p(n: int, p: int) -> Tuple[int, ...]:
    """Distribute ``n`` cards into exactly ``p`` near-equal piles."""
    if p < 1 or n < p:
        raise ValueError("need 1 <= p <= n")
    q, r = divmod(n, p)
    return (q + 1,) * r + (q,) * (p - r)


def balanced_overlap(sizes: Sequence[int]) -> Tuple[Tuple[int, ...], ...]:
    """Fixed near-balanced integer transportation table with matching margins.

    Source ``i`` hands its cards to destinations ``(offset+i) mod p`` onward,
    so every source spreads over at most ``min(len(sizes), size)``
    destinations and column sums equal the row sums (destination pile sizes
    are the same sequence ``sizes``, which keeps riffle capacity uniform
    across the round trip).
    """
    from collections import Counter
    p = len(sizes)
    out: List[Tuple[int, ...]] = []
    offset = 0
    for s in sizes:
        counts = Counter((offset + i) % p for i in range(s))
        out.append(tuple(counts[j] for j in range(p)))
        offset += s
    assert tuple(map(sum, zip(*out))) == tuple(sizes)
    return tuple(out)


def nonzero_cells(table: Sequence[Sequence[int]]) -> int:
    return sum(1 for row in table for c in row if c > 0)


# ---------------------------------------------------------------------------
# Exact chi-square machinery (randomized-count model certificate)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def eulerian(n: int) -> Tuple[int, ...]:
    """Eulerian numbers ``A(n, d)``, d = 0..n-1 (``A(0) = (1,)``)."""
    if n == 0:
        return (1,)
    old = eulerian(n - 1)
    return tuple((d + 1) * (old[d] if d < len(old) else 0)
                 + (n - d) * (old[d - 1] if d else 0)
                 for d in range(n))


def choose(n: int, k: int) -> int:
    return comb(n, k) if 0 <= k <= n else 0


@lru_cache(maxsize=None)
def local_chi2(s: int, r: int) -> Fraction:
    """Exact chi-square of r-pass forward GSR (a = 2**r words) vs uniform.

    Eulerian-mass form of ``s! * sum_d A(s,d) C(a+s-1-d, s)^2 / a^(2s) - 1``
    (s! cancels the inversion normalization; inversion preserves chi-square).
    """
    a = 2 ** r
    total = sum(c * choose(a + s - 1 - d, s) ** 2
                for d, c in enumerate(eulerian(s)))
    from math import factorial
    return Fraction(factorial(s) * total, a ** (2 * s)) - 1


def routing_chi2(sizes: Sequence[int], r: int) -> Fraction:
    """Source AND destination batches, independent noise coordinates."""
    prod = Fraction(1)
    for s in sizes:
        prod *= (1 + local_chi2(s, r)) ** 2
    return prod - 1


def chi2_feasible(chi2: Fraction, eps: Fraction) -> bool:
    """Exact test for the bound ``TV <= 1/2 sqrt(chi2) <= eps``.

    Never takes a square root: ``1/2 sqrt(chi2) <= eps  <=>  chi2 <= 4 eps^2``
    in exact rational arithmetic.
    """
    return chi2 <= 4 * eps * eps


def expected_chunks(sizes: Sequence[int]) -> Fraction:
    """E[number of nonempty chunks] under the model's count law."""
    n = sum(sizes)
    total = Fraction(0)
    for s in sizes:
        for t in sizes:
            total += 1 - Fraction(choose(n - t, s), choose(n, s))
    return total


# ---------------------------------------------------------------------------
# Pair-coupling / macro-coalescence machinery (ideal model certificate)
# ---------------------------------------------------------------------------

@lru_cache(maxsize=None)
def _uniform_parts(s: int, r: int) -> Tuple[int, int]:
    """``uniform_component(s, r)`` as ``(num, shift)`` with value ``num / 2**shift``.

    The denominator is always a power of two (``a = 2**r``), so cross-term
    sums can be accumulated in exact INTEGER arithmetic on one shared
    denominator — the profile showed per-term Fraction construction
    dominating family searches at larger n.
    """
    a = 1 << r
    if a < s:
        return (0, 0)
    num = 1
    for i in range(s):
        num *= a - i
    return (num, r * s)


@lru_cache(maxsize=None)
def uniform_component(s: int, r: int) -> Fraction:
    """Falling-factorial uniform component ``(a)_s / a^s`` with ``a = 2**r``."""
    num, shift = _uniform_parts(s, r)
    return Fraction(num, 1 << shift)


def finite_macro_q(sizes: Sequence[int], r: int,
                   table: Optional[Sequence[Sequence[int]]] = None) -> Fraction:
    """Exact uniform-component coalescence lower bound for two block rounds.

    ``table`` is the routing transportation table (rows/columns summing to
    ``sizes``); the default is :func:`balanced_overlap`.  The scaffold's
    derivation is table-generic: same-pile pairs coalesce at ``alpha_i`` in
    the first round, cross-pile pairs meet in a shared destination with
    probability ``c_ij c_hj/(n_i n_h)`` and coalesce there at ``beta_j``.

    Cross terms are accumulated as integers over the shared power-of-two
    denominator ``2**max_shift`` (exact, and much faster than per-term
    Fraction arithmetic; the returned value is bit-identical).
    """
    if sum(sizes) == 1:
        return Fraction(1)
    parts = [_uniform_parts(s, r) for s in sizes]
    a = [uniform_component(s, r) for s in sizes]
    vals = [a[i] for i, s in enumerate(sizes) if s >= 2]
    if len(sizes) == 1:
        return min(vals, default=Fraction(1))
    if table is None:
        table = balanced_overlap(sizes)
    big = max(shift for _, shift in parts)
    for i in range(len(sizes)):
        row_i = table[i]
        for h in range(i + 1, len(sizes)):
            row_h = table[h]
            num = 0
            for k in range(len(sizes)):
                nk, sk = parts[k]
                cij, chj = row_i[k], row_h[k]
                if nk and cij and chj:
                    num += cij * chj * nk * (1 << (big - sk))
            if num:
                vals.append(a[i] * a[h]
                            * Fraction(num, (sizes[i] * sizes[h]) << big))
    return min(vals, default=Fraction(1))


def cyclic_overlap_tables(sizes: Sequence[int], *, max_p: int = 20,
                          max_subsets: int = 200_000
                          ) -> Tuple[Tuple[Tuple[int, ...], ...], ...]:
    """Sparse cyclic routing tables covering every pile pair (equal sizes).

    For equal pile sizes ``s`` and a degree ``d`` dividing ``s``, source
    ``i`` sends one cell of ``s/d`` cards to each destination ``(i + sm)
    mod p`` for ``sm`` in a subset ``S`` of size ``d``.  Cyclic symmetry
    makes every column sum exactly ``s`` automatically.  ``S`` is accepted
    only when its difference set ``S - S`` covers all nonzero residues, so
    every pair of source piles shares at least one destination — the
    positivity the coupling bound needs for cross-pile pairs.  Fewer nonzero
    cells than the dense balanced table means a cheaper physical route
    ((k-p) cuts + (k-p) stacks + k moves); the trade is a smaller per-pair
    overlap in ``finite_macro_q``.  Returns deduplicated tables (cyclic
    shifts of one ``S`` give the same q and route cost, so one
    representative each), empty when sizes are unequal or ``p > max_p``.
    """
    from itertools import combinations
    p = len(sizes)
    if p < 2 or p > max_p or len(set(sizes)) != 1:
        return ()
    s = sizes[0]
    seen = set()
    out: List[Tuple[Tuple[int, ...], ...]] = []
    for d in range(2, p):
        if s % d:
            continue
        cell = s // d
        # Enumeration budget: skip degrees whose subset count is too large
        # (the dense table already covers the pair-coverage requirement).
        from math import comb
        if comb(p, d) > max_subsets:
            continue
        for S in combinations(range(p), d):
            diffs = {(x - y) % p for x in S for y in S} - {0}
            if len(diffs) < p - 1:
                continue  # some pile pair would never share a destination
            # row i puts `cell` at destinations (i+sm) % p for sm in S
            table = []
            for i in range(p):
                row = [0] * p
                for sm in S:
                    row[(i + sm) % p] = cell
                table.append(tuple(row))
            table = tuple(table)
            if tuple(map(sum, zip(*table))) != tuple(sizes):
                continue  # safety net; cyclic symmetry should guarantee it
            # canonical form: the lexicographically smallest cyclic shift
            shifts = tuple(table[i:] + table[:i] for i in range(p))
            canon = min(shifts)
            if canon in seen:
                continue
            seen.add(canon)
            out.append(table)
    return tuple(out)


def round_down_q(q: Fraction, ticks: int = 10 ** 6) -> Fraction:
    """Round a coalescence lower bound down; keeps ``(1-q)^t`` an upper bound."""
    return Fraction(q * ticks // 1, ticks)


def macro_tv_bound(n: int, q: Fraction, t: int,
                   *, all_pairs: bool = False) -> Fraction:
    """TV <= min(1, (n-1)(1-q)^t) — exact rational.

    ``all_pairs=True`` drops the transposition-chain factor: the coupled
    pair's all-pairs coalescence rate ``(1-q)^t`` certifies directly.  That
    step is NOT implied by the neighbor-only event analysis (scaffold G1
    caveat); it is supported by the exact pair-survival DP
    (``dev/human_shuffle_planner/calibrate_pair_coupling.py``:
    ``s_max(t) <= (1-q)^t`` at every measured instance) plus the averaging
    assembly (Lean ``tv_run_pointMass_le_of_pair_le``) once an all-pairs
    bound is verified.  The chained bound remains the proven fallback.
    """
    factor = 1 if all_pairs else (n - 1)
    return min(Fraction(1), factor * (1 - q) ** t)


def min_macros(n: int, q: Fraction, eps: Fraction,
               *, max_t: int = 65536, all_pairs: bool = False) -> Optional[int]:
    """Smallest ``t`` with ``macro_tv_bound(n, q, t) <= eps``, or None."""
    if q <= 0:
        return None
    if macro_tv_bound(n, q, 0, all_pairs=all_pairs) <= eps:
        return 0
    # Fast path (guide 3 §1.3): guess t from logs, then confirm the guess
    # and guess-1 with exact rational arithmetic.  A float guess can be off
    # by one near the threshold; only an exactly verified minimal t is
    # returned, and any mismatch falls through to the exact doubling /
    # bisection search below, so soundness is unchanged.  This replaces
    # ~2*log2(t) huge ``Fraction.__pow__`` evaluations by two small ones.
    factor = 1 if all_pairs else (n - 1)
    fq = float(q)
    if 0.0 < fq < 1.0:
        try:
            guess = floor(log(float(eps) / factor) / log1p(-fq))
        except (ValueError, OverflowError, ZeroDivisionError):
            guess = -1
        if 0 <= guess <= max_t and (
                macro_tv_bound(n, q, guess, all_pairs=all_pairs) <= eps
                and (guess == 0 or macro_tv_bound(
                    n, q, guess - 1, all_pairs=all_pairs) > eps)):
            return guess
    lo, hi = 0, 1
    while hi <= max_t and macro_tv_bound(n, q, hi, all_pairs=all_pairs) > eps:
        lo, hi = hi, hi * 2
    if hi > max_t:
        # Doubling stepped past the cap.  The bound is monotone in t, so a
        # certifying t <= max_t exists iff the bound already holds AT the
        # cap.  (Exactness matters for the cutoff path, which caps at
        # t_cap = cutoff // macro_floor, guide 3 §1.3; for the default
        # power-of-two max_t=65536 this branch is identical to the old
        # "hi > max_t -> None" abort.)
        if macro_tv_bound(n, q, max_t, all_pairs=all_pairs) > eps:
            return None
        hi = max_t
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if macro_tv_bound(n, q, mid, all_pairs=all_pairs) <= eps:
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------------------
# Plan certificates
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RoutingCertificate:
    """Everything a reviewer needs to re-check a routing incumbent.

    ``model`` is ``"ideal"`` or ``"randomized_counts"``; certificates from
    the two models are never mixed.  ``tv_upper`` is the exact rational TV
    bound from this module's declared bound; ``q_used`` (ideal) is the
    rounded-down ``q`` the bound was actually checked with.  For the
    randomized model the seconds are protocol expectations: ``canonical``
    prices the balanced realized table exactly through the interpreter;
    ``expected_seconds``/``worst_seconds`` extend it linearly in the chunk
    count at the canonical per-chunk marginal price (exact under constant
    pricing; a declared linearization under size-dependent pricing — the TV
    certificate is unaffected either way).
    """

    model: str
    n: int
    sizes: Tuple[int, ...]
    table: Tuple[Tuple[int, ...], ...]
    r: int
    macros: int
    riffles: int
    tv_upper: Fraction
    chi2: Optional[Fraction]
    q: Optional[Fraction]
    q_used: Optional[Fraction]
    expected_chunks: Optional[Fraction]
    worst_chunks: Optional[int]
    canonical_seconds: Fraction
    expected_seconds: Optional[Fraction]
    worst_seconds: Optional[Fraction]
    all_pairs: bool = False
    note: str = ""


@dataclass(frozen=True)
class RoutingPlan:
    cert: RoutingCertificate
    actions: Tuple[Action, ...]

    def execute(self, profile: HumanProfile) -> PlanExecution:
        return interpret(profile, self.actions, self.cert.n,
                         model=self.cert.model)


# ---------------------------------------------------------------------------
# Shared protocol builders
# ---------------------------------------------------------------------------

def _setup_cut_actions(sizes: Sequence[int]) -> List[Action]:
    """Sequential cuts splitting one pile into ``sizes``.

    ``cut(pile, k)`` leaves the first k cards as a fixed pile and the
    remainder one index later, so pile ``i`` of the layout is the running
    remainder and the relative offset is ``sizes[i]``.
    """
    return [Action("cut", (i, s)) for i, s in enumerate(sizes[:-1])]


def _final_stack_actions(p: int) -> List[Action]:
    return [Action("stack", (0, 1)) for _ in range(p - 1)]


def _route_fixed_seconds(profile: HumanProfile,
                         sizes: Sequence[int],
                         table: Sequence[Sequence[int]]) -> Fraction:
    """Exact interpreter-equivalent cost of one fixed-table repartition.

    Mirrors ``apply_action("route_fixed")``: source cuts at realized
    offsets, destination stacks at cumulative sizes, one move per nonzero
    chunk, no consultation.
    """
    total = Fraction(0)
    p = len(table)
    for i, size_i in enumerate(sizes):
        chunks = [table[i][j] for j in range(p) if table[i][j] > 0]
        at = 0
        for c in chunks[:-1]:
            at += c
            total += profile.cost("cut", s=size_i, k=at)
    for j in range(p):
        recv = [table[i][j] for i in range(p) if table[i][j] > 0]
        run = 0
        for c in recv[1:]:
            total += profile.cost("stack", s=run, t=c)
            run += c
    for row in table:
        for c in row:
            if c > 0:
                total += profile.cost("move_chunk", s=c)
    return total


def _overlap_plan_seconds(profile: HumanProfile, n: int,
                          sizes: Sequence[int],
                          table: Sequence[Sequence[int]],
                          r: int, t: int) -> Fraction:
    """Exact canonical seconds of the two-round overlap protocol.

    Setup cuts + t macros (2 rounds of [riffles + fixed route]) + final
    assembly stacks, all at exact profile prices.  The winning plan is
    verified against the interpreter once; exploration uses this mirror.
    """
    total = Fraction(0)
    remaining = n
    for i, s in enumerate(sizes[:-1]):
        total += profile.cost("cut", s=remaining, k=s)
        remaining -= s
    riffle_each = sum(profile.cost("riffle", s=s) for s in sizes if s >= 2)
    route = _route_fixed_seconds(profile, sizes, table)
    # Each macro is TWO rounds (A->B and B->A): two routes, two riffle rounds.
    total += t * (2 * r * riffle_each + 2 * route)
    cur = tuple(sizes)
    while len(cur) > 1:
        total += profile.cost("stack", s=cur[0], t=cur[1])
        cur = (cur[0] + cur[1],) + cur[2:]
    return total


def _candidate_families(profile: HumanProfile, n: int,
                        p_max: Optional[int]) -> List[Tuple[int, ...]]:
    """Near-balanced families with every pile >= 2 (riffle-able), plus the
    whole-deck single-pile family when ``n <= cap``."""
    cap = profile.max_riffle_cards
    families: List[Tuple[int, ...]] = []
    if n <= cap:
        families.append((n,))
    # Any p >= p_lo keeps every pile within the riffle capacity; piles of
    # size 1 can never be riffled, so they are excluded (their alpha is
    # identically 1 and the coalescence bound would be vacuous).
    p_lo = max(2, (n + cap - 1) // cap)
    if p_lo <= n:
        hi = p_max if p_max is not None else min(n // 2, 64)
        for p in range(p_lo, hi + 1):
            sizes = balanced_sizes_p(n, p)
            if min(sizes) >= 2 and max(sizes) <= cap:
                families.append(sizes)
    return families


# ---------------------------------------------------------------------------
# Deterministic overlap routing (ideal model)
# ---------------------------------------------------------------------------

def plan_deterministic_routing(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    *,
    r_max: int = 24,
    p_max: Optional[int] = None,
    all_pairs: bool = False,
    cutoff: Optional[Fraction] = None,
) -> Optional[RoutingPlan]:
    """Best feasible deterministic overlap plan in the searched family.

    Searches near-balanced pile families (all piles >= 2, plus the single
    whole-deck family when ``n <= cap``) and ``r = 1..r_max`` passes per
    pile per route.  For each family the macro count ``t`` is the smallest
    ``t`` with ``(n-1)(1-q)^t <= eps`` for the rounded-down ``q`` (or, with
    ``all_pairs=True``, with the chain-free ``(1-q)^t`` — see
    :func:`macro_tv_bound`; the certificate records which bound was used).
    A cheap per-single-pile lower bound on ``t`` prunes dominated
    ``(family, r)`` pairs before any exact cross-term computation.  Returns
    ``None`` when no member of the family is feasible within the searched
    domain — that is NOT a global infeasibility claim (see the H3 exclusion
    bounds).

    ``cutoff`` (optional; guide 3 §1.3) is the caller's incumbent cost:
    only plans STRICTLY cheaper than ``cutoff`` are considered, and each
    ``(table, r)`` is pruned with the exact per-macro cost floor
    ``2*route_floor + 2*r*riffle_each`` — if ``t_cap = cutoff // macro_floor``
    macros already fail the TV bound, every certifying plan here costs more
    than ``cutoff`` and is skipped without huge ``Fraction.__pow__``
    evaluations.  With ``cutoff=None`` the search is unbounded exactly as
    before; a caller that passes its incumbent keeps the same winner.
    """
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if not profile.has_cost("riffle"):
        raise ProfileError("deterministic routing needs a priced riffle")

    best: Optional[RoutingPlan] = None
    for sizes in _candidate_families(profile, n, p_max):
        p = len(sizes)
        if p == 1:
            plan = _build_single_pile_plan(profile, n, sizes, eps, r_max,
                                           all_pairs=all_pairs)
            if plan is not None and (best is None
                                     or plan.cert.canonical_seconds
                                     < best.cert.canonical_seconds):
                best = plan
            continue
        # Candidate routing topologies for this family: the dense balanced
        # table plus the sparse cyclic pair-covering tables (equal sizes
        # only).  Fewer nonzero cells means a cheaper physical route and a
        # smaller per-pair overlap; the search prices both exactly.
        tables: List[Tuple[Tuple[int, ...], ...]] = [balanced_overlap(sizes)]
        tables.extend(cyclic_overlap_tables(sizes))
        min_cut = (min(min(profile.cost("cut", s=s, k=kk)
                           for kk in range(1, s))
                       for s in sizes)
                   if profile.has_cost("cut") else Fraction(0))
        min_stack = (min(profile.cost("stack", s=sizes[i], t=sizes[i])
                         for i in range(p))
                     if profile.has_cost("stack") else Fraction(0))
        # Per-macro riffle cost (two rounds per macro), for the cutoff floor.
        riffle_each = sum(profile.cost("riffle", s=s) for s in sizes if s >= 2)

        for table in tables:
            k = nonzero_cells(table)
            # Exact rational lower bound on the per-route physical cost:
            # (k - p) cuts and stacks at minimum legal prices, k moves at
            # minimum chunk price.  Used only to prune the r-search.
            min_move = min(profile.cost("move_chunk", s=c)
                           for row in table for c in row if c > 0) \
                if profile.has_cost("move_chunk") else Fraction(0)
            route_floor = (k - p) * (min_cut + min_stack) + k * min_move

            for r in range(1, r_max + 1):
                # Exact per-macro cost floor for cutoff pruning: a macro is
                # two rounds of [riffle every pile + fixed route] and each
                # route costs at least route_floor.
                t_cap: Optional[int] = None
                if cutoff is not None:
                    macro_floor = 2 * route_floor + 2 * r * riffle_each
                    if macro_floor > 0:
                        t_cap = min(int(cutoff // macro_floor), 65536)
                # Cheap lower bound on t from the best single-pile component:
                # q <= min_i alpha_i, so t >= t(alpha_min).
                alpha_min = min(uniform_component(s, r)
                                for s in sizes if s >= 2)
                t_floor = min_macros(n, round_down_q(alpha_min), eps,
                                     all_pairs=all_pairs,
                                     max_t=65536 if t_cap is None else t_cap)
                if t_floor is None:
                    continue
                limit = (best.cert.canonical_seconds if best is not None
                         else None)
                if cutoff is not None and (limit is None or cutoff < limit):
                    limit = cutoff
                if limit is not None and 2 * t_floor * route_floor >= limit:
                    continue
                q_exact = finite_macro_q(sizes, r, table)
                q_used = round_down_q(q_exact)
                if t_cap is not None and macro_tv_bound(
                        n, q_used, t_cap, all_pairs=all_pairs) > eps:
                    # Even t_cap macros cannot certify this (table, r), so
                    # every certifying plan here costs more than cutoff.
                    continue
                t = min_macros(n, q_used, eps, all_pairs=all_pairs,
                               max_t=65536 if t_cap is None else t_cap)
                if t is None:
                    continue
                try:
                    seconds = _overlap_plan_seconds(profile, n, sizes, table,
                                                    r, t)
                except ProfileError:
                    continue  # a price this family needs is missing
                if limit is not None and seconds >= limit:
                    continue
                plan = _build_overlap_plan(profile, n, sizes, table, r, t,
                                           verify=True,
                                           all_pairs=all_pairs)
                if plan is not None:
                    best = plan
    return best


def _build_overlap_plan(profile: HumanProfile, n: int,
                        sizes: Tuple[int, ...],
                        table: Tuple[Tuple[int, ...], ...],
                        r: int, t: int, *,
                        verify: bool = False,
                        all_pairs: bool = False) -> Optional[RoutingPlan]:
    """Emit the overlap plan; ``canonical_seconds`` is exact analytic cost.

    With ``verify=True`` the emitted action list is additionally executed
    through the interpreter and its total required to match (used for the
    winning plan, not during exploration)."""
    actions: List[Action] = _setup_cut_actions(sizes)
    p = len(sizes)
    riffle_piles = [i for i, s in enumerate(sizes) if s >= 2]
    for _macro in range(t):
        for _round in range(2):  # A->B then B->A
            for i in riffle_piles:
                actions.append(Action("riffle", (i, r)))
            actions.append(Action("route_fixed", (table,)))
    actions.extend(_final_stack_actions(p))
    try:
        seconds = _overlap_plan_seconds(profile, n, sizes, table, r, t)
        if verify:
            ex = interpret(profile, actions, n, model="ideal")
            if ex.total_seconds != seconds:
                raise AssertionError(
                    "analytic overlap cost diverges from interpreter")
    except (ProfileError, PlanError):
        return None  # a price is missing or a capacity blocks this family
    q_exact = finite_macro_q(sizes, r, table)
    q_used = round_down_q(q_exact)
    riffles = t * 2 * r * len(riffle_piles)
    dense = tuple(table) == tuple(balanced_overlap(sizes))
    return RoutingPlan(
        cert=RoutingCertificate(
            model="ideal", n=n, sizes=sizes, table=table, r=r, macros=t,
            riffles=riffles,
            tv_upper=macro_tv_bound(n, q_used, t, all_pairs=all_pairs),
            chi2=None, q=q_exact, q_used=q_used,
            expected_chunks=None, worst_chunks=None,
            canonical_seconds=seconds,
            expected_seconds=None, worst_seconds=None,
            all_pairs=all_pairs,
            note=("two-round overlap routing, dense balanced table" if dense
                  else "two-round overlap routing, sparse cyclic pair-cover "
                       "table")),
        actions=tuple(actions))


def _build_single_pile_plan(profile: HumanProfile, n: int,
                            sizes: Tuple[int, ...], eps: Fraction,
                            r_max: int, *,
                            all_pairs: bool = False) -> Optional[RoutingPlan]:
    """Whole-deck repeated GSR (family ``sizes == (n,)``, ``n <= cap``)."""
    best: Optional[RoutingPlan] = None
    for r in range(1, r_max + 1):
        q_exact = finite_macro_q(sizes, r)
        q_used = round_down_q(q_exact)
        t = min_macros(n, q_used, eps, all_pairs=all_pairs)
        if t is None:
            continue
        actions = tuple(Action("riffle", (0, r)) for _ in range(t))
        ex = interpret(profile, actions, n, model="ideal")
        cand = RoutingPlan(
            cert=RoutingCertificate(
                model="ideal", n=n, sizes=sizes, table=((n,),), r=r,
                macros=t, riffles=t * r,
                tv_upper=macro_tv_bound(n, q_used, t, all_pairs=all_pairs),
                chi2=None, q=q_exact, q_used=q_used,
                expected_chunks=None, worst_chunks=None,
                canonical_seconds=ex.total_seconds,
                expected_seconds=None, worst_seconds=None,
                all_pairs=all_pairs,
                note="single-pile repeated whole-deck GSR"),
            actions=actions)
        if best is None or cand.cert.canonical_seconds < best.cert.canonical_seconds:
            best = cand
    return best


# ---------------------------------------------------------------------------
# Randomized-count routing (randomized_counts model, opt-in)
# ---------------------------------------------------------------------------

def plan_randomized_routing(
    profile: HumanProfile,
    n: int,
    eps: Fraction,
    *,
    r_max: int = 40,
    p_max: Optional[int] = None,
) -> Optional[RoutingPlan]:
    """Best feasible sampled-count routing plan in the searched family.

    Restricts to near-balanced pile families and a common pass count ``r``
    per pile per batch (source and destination), the same restriction the
    reference witness uses — but searches the pile count too.  Requires the
    profile to enable the model and price ``sample_counts``.  The deterministic
    support lower bound does NOT apply here.
    """
    if eps <= 0 or eps > 1:
        raise ValueError("epsilon must be in (0, 1]")
    if not profile.randomized_counts_enabled:
        raise ProfileError(
            "randomized-count routing is an explicit opt-in; this profile "
            "does not enable it")
    if not profile.has_cost("sample_counts"):
        raise ProfileError("randomized-count routing needs a priced "
                           "sample_counts consultation")
    if not profile.has_cost("riffle"):
        raise ProfileError("randomized-count routing needs a priced riffle")

    best: Optional[RoutingPlan] = None
    for sizes in _candidate_families(profile, n, p_max):
        if len(sizes) < 2:
            continue  # the single-pile family belongs to the ideal model
        table = balanced_overlap(sizes)
        k = nonzero_cells(table)
        # Smallest r with the exact chi-square certificate.
        r = 1
        while r <= r_max and not chi2_feasible(routing_chi2(sizes, r), eps):
            r += 1
        if r > r_max or not chi2_feasible(routing_chi2(sizes, r), eps):
            continue
        plan = _build_randomized_plan(profile, n, sizes, table, r, eps)
        if plan is not None and (best is None
                                 or plan.cert.expected_seconds
                                 < best.cert.expected_seconds):
            best = plan
    return best


def _build_randomized_plan(profile: HumanProfile, n: int,
                           sizes: Tuple[int, ...],
                           table: Tuple[Tuple[int, ...], ...],
                           r: int, eps: Fraction) -> Optional[RoutingPlan]:
    p = len(sizes)
    actions: List[Action] = _setup_cut_actions(sizes)
    riffle_piles = [i for i, s in enumerate(sizes) if s >= 2]
    for i in riffle_piles:                      # source-batch riffles
        actions.append(Action("riffle", (i, r)))
    actions.append(Action("route", (table,)))   # sampled counts realization
    for j in riffle_piles:                      # destination-batch riffles
        actions.append(Action("riffle", (j, r)))
    actions.extend(_final_stack_actions(p))
    try:
        ex = interpret(profile, actions, n, model="randomized_counts")
    except ProfileError:
        return None
    # Linear chunk-count extension at the canonical per-chunk marginal price
    # (exact under constant pricing; declared linearization otherwise).
    k_repr = nonzero_cells(table)
    marginal = _per_chunk_marginal(profile, table, sizes)
    chi2 = routing_chi2(sizes, r)
    k_expected = expected_chunks(sizes)
    w_chunks = min(n, p * p)
    return RoutingPlan(
        cert=RoutingCertificate(
            model="randomized_counts", n=n, sizes=sizes, table=table, r=r,
            macros=1, riffles=2 * r * len(riffle_piles),
            tv_upper=min(Fraction(1), Fraction(1, 2) * _sqrt_upper(chi2)),
            chi2=chi2, q=None, q_used=None,
            expected_chunks=k_expected, worst_chunks=w_chunks,
            canonical_seconds=ex.total_seconds,
            expected_seconds=ex.total_seconds + (k_expected - k_repr) * marginal,
            worst_seconds=ex.total_seconds + (w_chunks - k_repr) * marginal,
            note="sampled-count routing; canonical table = balanced overlap"),
        actions=tuple(actions))


def _per_chunk_marginal(profile: HumanProfile,
                        table: Tuple[Tuple[int, ...], ...],
                        sizes: Tuple[int, ...]) -> Fraction:
    """Exact average (cut+stack+move) price of one chunk in the canonical
    table: total route-phase chunk prices divided by the nonzero cell count.

    Cuts: source i contributes (nonzero_i - 1) cuts priced at cumulative
    offsets; stacks: destination j contributes (nonzero_j - 1) stacks at
    cumulative sizes; moves: one per nonzero cell.
    """
    total = Fraction(0)
    for i, size_i in enumerate(sizes):
        chunks = [table[i][j] for j in range(len(table)) if table[i][j] > 0]
        at = 0
        for c in chunks[:-1]:
            at += c
            total += profile.cost("cut", s=size_i, k=at)
    for j in range(len(table)):
        recv = [table[i][j] for i in range(len(table)) if table[i][j] > 0]
        run = 0
        for c in recv[1:]:
            total += profile.cost("stack", s=run, t=c)
            run += c
    for row in table:
        for c in row:
            if c > 0:
                total += profile.cost("move_chunk", s=c)
    k = nonzero_cells(table)
    return Fraction(total, k)


def _sqrt_upper(chi2: Fraction) -> Fraction:
    """Smallest dyadic rational >= sqrt(chi2) via integer Newton iteration.

    Exact rational certificate helper: keeps ``tv_upper`` a Fraction without
    ever needing irrational arithmetic.  Overshoots by < 2^-bits, so the
    feasibility claim ``chi2 <= 4 eps^2`` remains the authoritative test;
    this only formats the bound for reporting.
    """
    if chi2 <= 0:
        return Fraction(0)
    # Integer square root scaled by 2^60, rounded up.
    scale = 1 << 60
    val = chi2.numerator * scale * scale // chi2.denominator
    root = _isqrt_ceil(val)
    return Fraction(root, scale)


def _isqrt_ceil(m: int) -> int:
    if m <= 0:
        return 0
    r, shift = 0, 1 << (m.bit_length() // 2 + 1)
    while shift:
        r |= shift
        if r * r > m:
            r ^= shift
        shift >>= 1
    if r * r < m:
        r += 1
    return r


# ---------------------------------------------------------------------------
# Deterministic two-pile Bernoulli-Laplace family (A1, audit P1 2026-12-18)
# ---------------------------------------------------------------------------
#
# The Lean-proved 99-card protocol of
# ``Shufflemath/FiniteDeck/DeterministicCutCertificate.lean``
# (``deterministic99MinimalList_cost_and_tv``): the (50, 49) two-pile split;
# three phases of (24, 23) ideal binary GSR riffles interleaved with three
# 25-card deterministic block swaps ``twoPileSwap 99 50 25``; final (23, 23)
# phase.  187 riffles + 3 swaps, cost ``95*c0 + 92*c1 + 3*cCut``, and
# ``TV(pointMass d, protocol) < 1/1000`` for EVERY start deck ``d``.
#
# Planner alignment (all three pieces are exact identities, not estimates):
#
# * ``cut(0, 50)`` realizes the (50, 49) split: pile 0 = flat[0:50],
#   pile 1 = flat[50:99], flat deck unchanged.  The cut is a deterministic
#   bijection of the flat deck, so it does not affect the full-deck TV.
# * ``riffle(i, t)`` is ``t`` forward-GSR passes on pile ``i`` — the same
#   law as ``t`` applications of ``physicalPileKernel i 2`` (the per-pile
#   binary riffle) in the Lean protocol; ``physicalRiffleList`` repeats
#   exactly that kernel ``t i`` times per pile and the two piles' kernels
#   act on disjoint positions, so they commute.  Convention bridge (exact,
#   not an estimate): the planner's forward GSR position permutation is
#   the WORD-WISE INVERSE of the Lean stable-sort permutation —
#   ``perm_A(w) = sigma(w)^-1`` for every word and pile size (a
#   combinatorial identity; confirmed at every word for ``s <= 8`` in
#   ``tests/test_deterministic99_planner.py``).  So one
#   ``physicalPileKernel`` pass is the inverse kernel of one planner
#   riffle.  This plan's phase pattern is palindromic (R,R,swap x3, R,R),
#   so the plan laws satisfy ``law_P = inv#law_L`` (per-pass inversion +
#   reversal invariance of the iid word factors) and TV to uniform is
#   equal between conventions for EVERY start deck; the Lean ``1/1000``
#   bound transfers verbatim.  For non-palindromic patterns the law
#   identity can fail while TV equality still holds exactly (fixtures in
#   the test).  The general structural proof and the Lean formalization
#   of the bridge are A4's work; this candidate cites the theorem.
# * ``route_fixed(((m-k, k), (k, N-m-k)))`` on the ``(m, N-m)`` layout
#   extracts chunks at cumulative source offsets, so destination pile 0 =
#   ``pile0[:m-k] ++ pile1[:k]`` and pile 1 = ``pile0[m-k:] ++ pile1[k:]``
#   — exactly the content rearrangement of ``twoPileSwap N m k`` (the
#   involution swapping flat blocks ``[m-k, m) <-> [m, m+k)``) for ANY
#   within-pile order, before or after riffles.
#
# The TV certificate is therefore the Lean theorem's ``1/1000`` — no
# pair-coupling relaxation, no q-bound.  The plan is offered only where the
# theorem applies: ``n == 99``, ideal model, ``eps >= 1/1000``, and a
# profile that can legally price the plan (riffle capacity >= 50).

#: The certified protocol's parameters (exact Lean constants).
DETERMINISTIC99_N = 99
DETERMINISTIC99_SPLIT = (50, 49)           #: twoPileCap99
DETERMINISTIC99_PHASES = ((24, 23),) * 3  #: minimalPhaseCounts, three times
DETERMINISTIC99_FINAL_PHASE = (23, 23)    #: finalPhaseCounts
DETERMINISTIC99_EXCHANGE_K = 25           #: the three size-25 block swaps
#: Lean-proved full-deck TV bound from every start deck.  The theorem states
#: ``TV < 1/1000``; the EXACT certified scalar is
#: ``q3 + 4*(rifflePassTV 50 19 + rifflePassTV 49 18)`` ~ 9.4015e-4, reported
#: as ``tv_upper`` by :func:`plan_deterministic_exchange` (the rounded 1/1000
#: is the gating threshold, not the tightest certificate).
DETERMINISTIC99_TV = Fraction(1, 1000)
_DETERMINISTIC99_EXACT_TV = None  #: lazily computed exact certified scalar


def deterministic99_certified_tv() -> Fraction:
    """Exact certified full-deck TV scalar for the 99-card family148 plan.

    ``q3 + 4*(single_tv(50, 19) + single_tv(49, 18))`` — the same exact
    rational telescope budget proved ``< 1/1000`` in
    ``DeterministicFamily99.lean`` (``family148_collision_scalar``).  Computed
    live from :mod:`experiments.literature_model_checks` and cached.
    """
    global _DETERMINISTIC99_EXACT_TV
    if _DETERMINISTIC99_EXACT_TV is None:
        fixed_exchange_tv, _chain, single_tv = _two_pile_exact_scalars()
        m, o = DETERMINISTIC99_SPLIT
        q3 = fixed_exchange_tv(DETERMINISTIC99_N, m, DETERMINISTIC99_EXCHANGE_K, 3)
        _DETERMINISTIC99_EXACT_TV = (
            q3 + 4 * (single_tv(m, 19) + single_tv(o, 18)))
    return _DETERMINISTIC99_EXACT_TV

#: The certified family protocol (P1): four identical (19, 18) phases — the
#: exact-telescope optimum over the certified (50, 49) split found by the P1
#: dynamic program (148 riffles).  Same split, same size-25 block swaps, same
#: 1/1000 certificate; cost ``76*c0 + 72*c1 + 3*cCut`` (482 s at the
#: reference profile), strictly below the 187-riffle protocol above.  The
#: exact per-phase budget is the ``rifflePassTV`` row bound
#: ``q3 + 4 * (rifflePassTV 50 19 + rifflePassTV 49 18) < 1/1000``
#: (``family148_collision_scalar``), NOT the pair-collision counting bound
#: (which cannot certify r = 19).
DETERMINISTIC99_FAMILY_PHASES = ((19, 18),) * 4


def deterministic99_exchange_actions() -> Tuple[Action, ...]:
    """The certified 99-card protocol as an interpreter action list.

    ``cut(0, 50)`` then, per phase, ``riffle(0, r0)``, ``riffle(1, r1)``
    and (between phases only) the ``route_fixed`` block swap; the final
    phase has no trailing swap.  Mirrors
    ``deterministic99MinimalList`` = rifflePhase ++ [cut] ++ ... ++ [cut]
    ++ rifflePhase ++ [cut] ++ ... ++ [cut] ++ finalPhase.
    """
    n = DETERMINISTIC99_N
    m = DETERMINISTIC99_SPLIT[0]
    k = DETERMINISTIC99_EXCHANGE_K
    table = ((m - k, k), (k, n - m - k))  # ((25, 25), (25, 24))
    actions: List[Action] = [Action("cut", (0, m))]
    phases = list(DETERMINISTIC99_PHASES) + [DETERMINISTIC99_FINAL_PHASE]
    for phase_no, (r0, r1) in enumerate(phases):
        actions.append(Action("riffle", (0, r0)))
        actions.append(Action("riffle", (1, r1)))
        if phase_no < len(DETERMINISTIC99_PHASES):
            actions.append(Action("route_fixed", (table,)))
    return tuple(actions)


def deterministic99_family148_actions() -> Tuple[Action, ...]:
    """The certified 148-riffle family protocol as an interpreter action list.

    ``cut(0, 50)`` then, per phase, ``riffle(0, 19)``, ``riffle(1, 18)``
    and (between phases only) the ``route_fixed`` block swap; four identical
    ``(19, 18)`` phases, three swaps, no trailing swap.  Mirrors
    ``deterministic99Family148List`` = phase ++ [cut] ++ phase ++ [cut]
    ++ phase ++ [cut] ++ phase with four identical phases.
    """
    n = DETERMINISTIC99_N
    m = DETERMINISTIC99_SPLIT[0]
    k = DETERMINISTIC99_EXCHANGE_K
    table = ((m - k, k), (k, n - m - k))  # ((25, 25), (25, 24))
    actions: List[Action] = [Action("cut", (0, m))]
    phases = list(DETERMINISTIC99_FAMILY_PHASES)
    for phase_no, (r0, r1) in enumerate(phases):
        actions.append(Action("riffle", (0, r0)))
        actions.append(Action("riffle", (1, r1)))
        if phase_no < len(phases) - 1:
            actions.append(Action("route_fixed", (table,)))
    return tuple(actions)


def plan_deterministic_exchange(
    profile: HumanProfile, n: int, eps: Fraction, *,
    model: str = "ideal",
) -> Optional[Tuple[Fraction, Fraction, Tuple[Action, ...], Tuple[str, ...]]]:
    """Interpreter-verified incumbent from the certified 99-card protocols.

    Presents the cheapest certified protocol the interpreter can price: the
    148-riffle family protocol (482 s at the reference profile) when its
    gating applies, else the 187-riffle protocol (599 s).  Returns
    ``(cost, tv_upper, actions, notes)`` — the cost is exactly the
    interpreter's validated pricing — or ``None`` when no theorem applies:
    ``n != 99``, non-ideal model, ``eps < 1/1000`` (the plans only certify
    TV < 1/1000, so they are feasible exactly at ``eps >= 1/1000``), or a
    profile that cannot legally/priceably execute the plan.
    """
    if n != DETERMINISTIC99_N:
        return None
    if model != "ideal":
        return None
    if eps < DETERMINISTIC99_TV:
        return None
    if profile.max_riffle_cards < DETERMINISTIC99_SPLIT[0]:
        return None  # piles are 50 and 49; riffles and routes need cap >= 50
    actions = deterministic99_family148_actions()
    try:
        ex = interpret(profile, actions, n, model=model,
                       expect_final_single_pile=False)
    except (PlanError, ProfileError):
        return None
    notes = (
        "Lean-proved deterministic 99-card two-pile family protocol: 148 "
        "ideal binary GSR riffles (76 on the 50-pile, 72 on the 49-pile, "
        "four identical (19,18) phases) + 3 size-25 block swaps; full-deck "
        "TV < 1/1000 from EVERY start deck "
        "(deterministic99Family148_cost_and_tv, "
        "Shufflemath/FiniteDeck/DeterministicFamily99.lean).  Exact "
        "telescope budget q3 + 4*(rifflePassTV 50 19 + rifflePassTV 49 18) "
        "< 1/1000 (family148_collision_scalar) — the P1 dynamic-program "
        "optimum over the (50,49) split under the exact row bound; a cost-147 "
        "plan is not certified by this family bound (the bound, not the "
        "grammar, is what fails — this is NOT a proof of infeasibility).  "
        "Alignment: cut(0,50) = the (50,49) split; "
        "riffle(i,t) = t physicalPileKernel-i-2 passes; "
        "route_fixed(((25,25),(25,24))) = twoPileSwap 99 50 25 on the flat "
        "deck (tested).  Convention bridge: the planner's forward GSR "
        "permutation is the word-wise inverse of the Lean stable-sort "
        "permutation (perm_A(w) = sigma(w)^-1; tested for all words, pile "
        "sizes <= 8), so this palindromic four-phase pattern has law_P = "
        "inv#law_L and equal TV to uniform between conventions for every "
        "start deck (exact rational fixtures at n=8 in the tests); the Lean "
        "TV bound transfers verbatim.  Machine-checked bridge in Lean: A4.  "
        "The 187-riffle protocol (deterministic99MinimalList, 599 s) remains "
        "the counting-bound certificate and a strict fallback.",
    )
    return ex.total_seconds, deterministic99_certified_tv(), actions, notes


# ---------------------------------------------------------------------------
# General two-pile family for N <= 2*cap (review priority 1, A3 quick win)
# ---------------------------------------------------------------------------

TWO_PILE_X_MAX = 4
TWO_PILE_R_MAX = 45
_fixed_exchange_tv_cached = None  # lazily wrapped in _two_pile_exact_scalars
_exchange_chain_cached = None  # lazily wrapped in _two_pile_exact_scalars


def _two_pile_exact_scalars():
    """Exact finite-arithmetic TV scalars from literature_model_checks.

    ``fixed_exchange_tv(n, m, k, X)`` is the original-pile count-chain TV
    (hypergeometric target, exact rational transitions), ``exchange_chain(n,
    m, k, tmax)`` returns ``[q_0, ..., q_tmax]`` in one integer sweep (same
    values, guide 3 §1.2), and ``single_tv(s, r)`` is the exact a-shuffle TV
    of one pile under r full riffle passes.  All are exact ``Fraction``
    values; the import follows the same repo-root ``sys.path`` pattern used
    elsewhere in ``experiments/``.
    """
    import os
    import sys
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    if root not in sys.path:
        sys.path.insert(0, root)
    from experiments.literature_model_checks import (chain, fixed_exchange_tv,
                                                     single_tv)
    # fixed_exchange_tv is not cached upstream; wrap it at MODULE level so the
    # search does not recompute the same (n, m, k, X) chain across calls and
    # r0 scans.  single_tv is lru_cached upstream (2026-12-23, guide 3 §1.2).
    global _fixed_exchange_tv_cached, _exchange_chain_cached
    if _fixed_exchange_tv_cached is None:
        _fixed_exchange_tv_cached = lru_cache(maxsize=None)(fixed_exchange_tv)
    if _exchange_chain_cached is None:
        _exchange_chain_cached = lru_cache(maxsize=None)(chain)
    return _fixed_exchange_tv_cached, _exchange_chain_cached, single_tv


def two_pile_family_actions(m: int, o: int, k: int, X: int,
                            phases: Sequence[Tuple[int, int]]) -> Tuple[Action, ...]:
    """The general two-pile family protocol: ``cut(0, m)`` then, per phase,
    ``riffle(0, r0)``, ``riffle(1, r1)`` and (between phases only) the
    ``route_fixed`` block swap with table ``((m-k, k), (k, o-k))``.

    This mirrors ``deterministic99_family148_actions`` for arbitrary
    ``(n, m, o, k, X, phases)``; the 99-card instance is
    ``m=50, o=49, k=25, X=3, phases=((19,18),)*4``.
    """
    n = m + o
    table = ((m - k, k), (k, o - k))
    actions: List[Action] = [Action("cut", (0, m))]
    for phase_no, (r0, r1) in enumerate(phases):
        actions.append(Action("riffle", (0, r0)))
        actions.append(Action("riffle", (1, r1)))
        if phase_no < len(phases) - 1:
            actions.append(Action("route_fixed", (table,)))
    return tuple(actions)


def two_pile_family_tv_bound(n: int, m: int, k: int, X: int,
                             phases: Sequence[Tuple[int, int]]) -> Fraction:
    """Exact rational full-deck TV bound for the two-pile family protocol.

    ``q_X + sum_phases (d_m(r0) + d_o(r1))`` where ``q_X`` is the
    original-pile count-chain TV (ideal exchange mixing) and each
    ``d_s(r) = single_tv(s, r)`` is the exact per-pass pile TV.  There are
    ``X+1`` phases, so with uniform phases ``(r0, r1)`` this is
    ``q_X + (X+1)*(d_m(r0) + d_o(r1))`` — the same telescoping assembly
    proved for the 99-card family in ``DeterministicFamily99.lean``; the
    general Lean theorem over ``(n, m, k, X, r)`` is the pending certification
    for non-99 instances.
    """
    fixed_exchange_tv, _chain, single_tv = _two_pile_exact_scalars()
    o = n - m
    q = fixed_exchange_tv(n, m, k, X)
    return q + sum(
        single_tv(m, r0) + single_tv(o, r1) for r0, r1 in phases)


def plan_two_pile_family(
    profile: HumanProfile, n: int, eps: Fraction, *,
    model: str = "ideal",
    x_max: int = TWO_PILE_X_MAX,
    r_max: int = TWO_PILE_R_MAX,
) -> Optional[Tuple[Fraction, Fraction, Tuple[Action, ...], Tuple[str, ...]]]:
    """Cheapest certified two-pile family plan for ``n <= 2*cap``.

    Searches the family ``cut(0, m)`` + X+1 phases of ``riffle(0, r0)``,
    ``riffle(1, r1)`` + X block swaps with table ``((m-k, k), (k, o-k))``
    over ``max(1, n-cap) <= m <= min(n-1, cap)``, ``1 <= k < min(m, o)``,
    ``1 <= X <= x_max``, ``1 <= r0, r1 <= r_max``.  For each ``(m, k, X)``
    the exact rational count-chain TV ``q_X`` is computed once; then the
    cheapest feasible ``(r0, r1)`` is found by scanning ``r0`` ascending and
    taking the minimal ``r1`` that keeps ``(X+1)*(d_m(r0) + d_o(r1)) <= eps -
    q_X``.  The search ranks candidates by formula cost and exact TV bound
    (deterministic tie-break: cheaper cost, then larger ``m`` — the certified
    99-card family is the ``m=50`` split — then tighter bound, then smaller
    ``k``); only the winning plan is priced through the interpreter, and the
    returned ``cost`` is the interpreter's validated pricing.  The returned
    ``tv_upper`` is the exact rational bound
    ``q_X + (X+1)*(d_m(r0) + d_o(r1))``.

    Returns ``(cost, tv_upper, actions, notes)`` or ``None`` when no family
    plan meets ``eps`` within the search grid, or when the profile cannot
    legally execute the plan.  This family generalizes the Lean-proved
    99-card two-pile protocol (``DeterministicFamily99.lean``) to every
    ``n <= 2*cap``; the general Lean theorem over ``(n, m, k, X, r)`` is the
    pending certification (campaign item A3).
    """
    if model != "ideal":
        return None
    cap = profile.max_riffle_cards
    if n < 2 or n > 2 * cap:
        return None
    _fixed_exchange_tv, exchange_chain, single_tv = _two_pile_exact_scalars()
    # Search by exact rational TV bound and formula cost (fast); price only
    # the final winner through the interpreter (authoritative).  Formula cost
    # for the family: initial cut + X route_fixed 2x2 swaps +
    # (X+1)*(riffle(0,r0) + riffle(1,r1)).  The interpreter's pricing is the
    # reported cost; the formula is only the search heuristic.
    best = None  # (formula_cost, tv, m, k, X, phases, actions, q)
    best_key = None
    m_lo = max(1, n - cap)
    m_hi = min(n - 1, cap)
    for m in range(m_lo, m_hi + 1):
        o = n - m
        # k ranges over 1..min(m,o)-1 (full swap k=min(m,o) gives no mixing)
        for k in range(1, min(m, o)):
            # One integer sweep yields every q_X for this (m, k) at once
            # (guide 3 §1.2); the values are identical to the per-X
            # fixed_exchange_tv calls this replaces.
            qs = exchange_chain(n, m, k, x_max)
            for X in range(1, x_max + 1):
                q = qs[X]
                if q > eps:
                    continue
                budget_phases = eps - q
                for r0 in range(1, r_max + 1):
                    dm = single_tv(m, r0)
                    rem = budget_phases - (X + 1) * dm
                    if rem < 0:
                        continue
                    r1 = None
                    for rr in range(1, r_max + 1):
                        if (X + 1) * single_tv(o, rr) <= rem:
                            r1 = rr
                            break
                    if r1 is None:
                        continue
                    tv = q + (X + 1) * (dm + single_tv(o, r1))
                    assert tv <= eps
                    # formula cost (search heuristic; interpreter prices the
                    # winner): initial cut + X route_fixed 2x2 swaps +
                    # (X+1)*(r0 + r1) riffle passes, each priced by the
                    # profile's per-pass riffle cost (size-independent at the
                    # reference profile, but the formula stays general).
                    fcost = profile.cost("cut") + X * (
                        2 * profile.cost("cut") + 2 * profile.cost("stack")
                        + 4 * profile.cost("move_chunk")) + (
                        (X + 1) * (r0 * profile.cost("riffle", s=m)
                                   + r1 * profile.cost("riffle", s=o)))
                    phases = ((r0, r1),) * (X + 1)
                    actions = two_pile_family_actions(m, o, k, X, phases)
                    # Deterministic tie-break: cheapest formula cost; among
                    # equal-cost plans prefer the LARGER pile m (the certified
                    # 99-card family is the m=50 split, not the mirror m=49
                    # split — same q_X, tighter d_m + d_o), then the tighter
                    # TV bound, then smaller k.
                    key = (fcost, -m, tv, k)
                    if best is None or key < best_key:
                        best = (fcost, tv, m, k, X, phases, actions, q)
                        best_key = key
    if best is None:
        return None
    fcost, tv, m, k, X, phases, actions, q = best
    # price the winning plan through the interpreter (authoritative)
    try:
        ex = interpret(profile, actions, n, model=model,
                       expect_final_single_pile=False)
    except (PlanError, ProfileError):
        return None
    cost = ex.total_seconds
    o = n - m
    r0, r1 = phases[0]
    notes = (
        f"General two-pile family plan for n={n}: split=({m},{o}), "
        f"exchange k={k}, X={X} block swaps, {X + 1} identical phases "
        f"riffle(0,{r0}) + riffle(1,{r1}).  Exact rational TV bound "
        f"q{X} + ({X + 1})*(d_{m}({r0}) + d_{o}({r1})) = {float(tv):.6g} "
        f"<= eps={float(eps):.6g}.  This mirrors the Lean-proved 99-card "
        f"family (DeterministicFamily99.lean: family148_collision_scalar, "
        f"q3 + 4*(rifflePassTV 50 19 + rifflePassTV 49 18) < 1/1000); the "
        f"general Lean theorem over (n, m, k, X, r) is the pending "
        f"certification for non-99 instances (campaign item A3).  Cost "
        f"{float(cost):.6g}s is the interpreter's validated pricing "
        f"(initial cut + {X} route_fixed 2x2 swaps + "
        f"{X + 1}*(riffle(0,{r0}) + riffle(1,{r1}))).",
    )
    return cost, tv, actions, notes