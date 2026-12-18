"""Redistribution-information / entropy-knapsack probe (2026-12-17).

Candidate theorems for **operator direction 2** (lower bounds), tested on
small exact examples before any Lean formalization.  Companion to the
research note ``docs/planning/2026-12-17-redistribution-information-probe.md``.

Four questions, answered in exact rational arithmetic (high-precision decimal
for the irrational logarithms):

(A) **Entropy continuity.**  A law within TV <= eps of uniform on ``m``
    outcomes has entropy ``H >= log2(m) - h(eps) - eps*log2(m-1)``
    (scaffold F1; ``h`` = binary entropy).  Verified on the extremal
    one-atom-raised perturbation family for small ``m``.

(B) **Entropy is dominated by support -- the entropy knapsack can never beat
    the support knapsack.**  For every distribution ``H <= log2(support)``,
    equality iff uniform on the support.  The forward GSR noise on ``s`` cards
    has entropy ``h_s = s - (s+1)log2(s+1)/2^s`` and support ``2^s - s``, and
    ``h_s < log2(2^s - s)`` strictly for every ``s >= 2``.  Hence the entropy
    knapsack (sum ``h_s`` >= deficit) is *weaker* than the support knapsack
    (product ``2^s - s`` >= ``(1-eps) n!``) at every deck size and profile --
    the operator's "single-riffle entropy deficit is negligible" note, made
    exact.  Verified for ``s = 2..14`` and by computing both knapsacks at
    N=500.

(C) **Membership-pattern (redistribution) entropy accounting.**  The pile
    membership pattern (which cards sit in each position block) is a
    projection of the deck, so its TV is <= the deck TV: a redistribution
    bound is a *necessary* condition, never stronger than the deck bound.
    For a cut-and-route macro (within-pile forward GSR, then the fixed-table
    chunk-stack route) this computes the EXACT membership distribution from
    the ordered deck and verifies:
      * per-macro membership entropy injected <= sum_i h_{n_i} (GSR cap);
      * the fixed routing table restricts the membership support to at most
        ``(prod_i n_i!)/(prod_ij c_ij!)`` patterns (the cell-fiber count of
        strategy doc D) -- a genuine redistribution obstruction;
      * membership entropy stays <= log2(N!/prod n_j!) (uniform membership
        entropy), the deficit tracking the injected entropy.

(D) **Bound comparison.**  Deck-support vs membership-fiber macro counts on
    small decks.  Expectation from (B)/(C): the deck support count dominates.

Run: python3 dev/human_shuffle_planner/redistribution_info_probe.py
"""
import math
import sys
from decimal import Decimal, getcontext
from fractions import Fraction as F

getcontext().prec = 60
REPO = "/home/joncrall/code/shufflemath"
sys.path.insert(0, REPO + "/dev/human_shuffle_planner")
sys.path.insert(0, REPO)
from reference import forward_noise  # noqa: E402
from experiments.human_shuffle import bounds as B  # noqa: E402
from experiments.human_shuffle.profile import load_profile  # noqa: E402

TWO = Decimal(2)
NEG = Decimal(-10) ** 40


# ---------------------------------------------------------------- decimal log
def dlog2(x) -> Decimal:
    """log2 of an exact nonnegative rational (Fraction or Decimal), 60 digits."""
    if isinstance(x, F):
        if x == 0:
            return NEG
        return Decimal(x.numerator).ln() / TWO.ln() - \
            Decimal(x.denominator).ln() / TWO.ln()
    d = Decimal(x)
    if d == 0:
        return NEG
    return d.ln() / TWO.ln()


def entropy_bits(law) -> Decimal:
    """Shannon entropy (bits) of an exact rational law."""
    h = Decimal(0)
    for p in law.values():
        if p > 0:
            pd = Decimal(p.numerator) / Decimal(p.denominator)
            h -= pd * dlog2(pd)
    return h


def binary_entropy(eps: F) -> Decimal:
    if eps <= 0 or eps >= 1:
        return Decimal(0)
    e = Decimal(eps.numerator) / Decimal(eps.denominator)
    return -(e * dlog2(e) + (Decimal(1) - e) * dlog2(Decimal(1) - e))


# ---------------------------------------------------------------- riffle data
def riffle_entropy(s: int) -> Decimal:
    """Entropy of the forward GSR noise on s cards, from the literal word
    law (forward_noise), not the closed form."""
    noise = {}
    for perm, w in forward_noise(s):
        noise[perm] = noise.get(perm, F(0)) + w
    return entropy_bits(noise)


def riffle_closed_form(s: int) -> Decimal:
    """h_s = s - (s+1)log2(s+1)/2^s (the verified spectral-probe formula)."""
    return Decimal(s) - (Decimal(s + 1) * dlog2(Decimal(s + 1))) / \
        Decimal(2 ** s)


# ---------------------------------------------------------------- membership
def spans_of(sizes):
    out, st = [], 0
    for s in sizes:
        out.append(tuple(range(st, st + s)))
        st += s
    return tuple(out)


def membership(deck, spans):
    """Pile membership pattern: per block, the sorted cards it holds."""
    return tuple(tuple(sorted(deck[i] for i in b)) for b in spans)


def route_perm(n, sizes, table):
    """Position map T[old] = new of the chunk-stack route."""
    p = len(sizes)
    spans = spans_of(sizes)
    offsets = [[sum(table[i][j] for j in range(k)) for k in range(p)]
               for i in range(p)]
    src = []
    for j in range(p):
        for i in range(p):
            lo = spans[i][0]
            at = lo + offsets[i][j]
            for k in range(table[i][j]):
                src.append(at + k)
    T = [0] * n
    for pos, old in enumerate(src):
        T[old] = pos
    return T


def _noise_combos(noise_laws):
    combos = [()]
    for law in noise_laws:
        combos = [c + (perm,) for c in combos for perm in law]
    return combos


def apply_macro(deck_law, n, sizes, table, noise_laws, combos):
    """Compose ONE cut-and-route macro into an exact deck distribution
    {deck: mass}: within-pile forward GSR, then the chunk-stack route."""
    spans = spans_of(sizes)
    T = route_perm(n, sizes, table)
    new_law = {}
    for deck, mass in deck_law.items():
        for combo in combos:
            cmass = mass
            for lawi, perm in zip(noise_laws, combo):
                cmass *= lawi[perm]
            d = deck
            for pile, perm in zip(spans, combo):
                new = list(d)
                for k in range(len(pile)):
                    new[pile[k]] = d[pile[perm[k]]]
                d = tuple(new)
            routed = [0] * n
            for old in range(n):
                routed[T[old]] = d[old]
            key = tuple(routed)
            new_law[key] = new_law.get(key, F(0)) + cmass
    return {k: v for k, v in new_law.items() if v}


def membership_law(deck_law, spans):
    out = {}
    for deck, mass in deck_law.items():
        key = membership(deck, spans)
        out[key] = out.get(key, F(0)) + mass
    return {k: v for k, v in out.items() if v}


def cell_fiber_bound(sizes, table):
    """(prod_i n_i!)/(prod_ij c_ij!): the maximum number of membership
    patterns one fixed-table routing can reach (strategy doc D cell fiber)."""
    num = 1
    for s in sizes:
        num *= math.factorial(s)
    den = 1
    for row in table:
        for c in row:
            den *= math.factorial(c)
    return num // den


def tv_to_uniform(law, m):
    """TV(law, uniform_m) for an exact law on m outcomes (missing atoms
    count as uniform mass)."""
    u = F(1, m)
    s = sum(abs(v - u) for v in law.values()) + (m - len(law)) * u
    return s / 2


# ---------------------------------------------------------------- (A)
def probe_entropy_continuity():
    print("(A) entropy continuity  H(mu) >= log2(m) - h(eps) - eps*log2(m-1)")
    ok_all = True
    for m in (4, 6, 8, 12):
        for eps in (F(1, 10), F(1, 100), F(1, 1000)):
            epsd = Decimal(eps.numerator) / Decimal(eps.denominator)
            bound = dlog2(Decimal(m)) - binary_entropy(eps) \
                - epsd * dlog2(Decimal(m - 1))
            # extremal family: raise atom 0 by a (TV = a), lower the rest
            # evenly; the TV=eps member is the most-concentrated test point.
            mu0 = F(1, m) + eps
            rest = (F(1) - mu0) / (m - 1)
            law = {0: mu0}
            for i in range(1, m):
                law[i] = rest
            tv = tv_to_uniform(law, m)
            h = entropy_bits(law)
            margin = h - bound
            ok = (tv <= eps) and (margin >= 0)
            ok_all &= ok
            print(f"    m={m:2d} eps={float(eps):<6g}: TV={float(tv):.6f} "
                  f"(<=eps: {tv <= eps})  min-family H={float(h):.6f}  "
                  f"bound={float(bound):.6f}  margin={float(margin):+.2e}  "
                  f"{'OK' if ok else 'VIOLATION'}")
    print(f"    (A) continuity inequality holds on all tested cases: {ok_all}")
    return ok_all


# ---------------------------------------------------------------- (B)
def probe_entropy_dominated_by_support():
    print("\n(B) entropy <= log2(support): the entropy knapsack is dominated")
    ok_all = True
    for s in range(2, 15):
        h = riffle_entropy(s)
        hcf = riffle_closed_form(s)
        sup = B.riffle_support(s)
        logsup = dlog2(Decimal(sup))
        dominated = h < logsup
        cf_match = abs(h - hcf) < Decimal("1e-30")
        ok_all &= dominated and cf_match
        print(f"    s={s:2d}: H={float(h):.6f}  h_s(closed)={float(hcf):.6f} "
              f"(match={cf_match})  log2(2^s-s)={float(logsup):.6f}  "
              f"H<log2(supp)={dominated}  gap={float(logsup - h):.2e}")
    print(f"    (B) H < log2(support) strictly for all s=2..14: {ok_all}")
    return ok_all


def probe_knapsack_comparison(n, eps):
    print(f"\n(B') knapsack comparison at N={n}, eps={float(eps):g} "
          f"(reference profile, cap=50)")
    prof = load_profile(REPO + "/examples/profiles/reference_constant_time.json")
    sup_lb, sup_note = B.profile_time_lower_bound(prof, n, eps, cap=50)
    cap = 50
    deficit = dlog2(Decimal(math.factorial(n))) - binary_entropy(eps) \
        - (Decimal(eps.numerator) / Decimal(eps.denominator)) \
        * dlog2(Decimal(math.factorial(n) - 1))
    best_bps, best_s = Decimal(0), None
    for s in range(2, cap + 1):
        cost = prof.cost("riffle", s=s)
        bps = riffle_closed_form(s) / (Decimal(cost.numerator)
                                       / Decimal(cost.denominator))
        if bps > best_bps:
            best_bps, best_s = bps, s
    ent_lb = deficit / best_bps if best_bps > 0 else None
    print(f"    support knapsack LB : {float(sup_lb):.4f} s  ({sup_note})")
    if ent_lb is not None:
        print(f"    entropy knapsack LB : {float(ent_lb):.4f} s  "
              f"(best size s={best_s}, deficit={float(deficit):.2f} bits)")
        print(f"    entropy <= support  : {float(ent_lb) <= float(sup_lb)}   "
              f"(ratio {float(ent_lb) / float(sup_lb):.4f})")
    return sup_lb, ent_lb


# ---------------------------------------------------------------- (C)
def probe_membership_accounting(n, sizes, table, n_macros):
    print(f"\n(C) membership accounting  N={n} sizes={sizes} table={table}")
    spans = spans_of(sizes)
    noise_laws = [dict(forward_noise(s)) for s in sizes]
    uniform_mem = math.factorial(n)
    for s in sizes:
        uniform_mem //= math.factorial(s)
    log_uniform_mem = dlog2(Decimal(uniform_mem))
    gsr_cap = sum(riffle_closed_form(s) for s in sizes)
    fiber = cell_fiber_bound(sizes, table)
    riffle_prod = 1
    for law in noise_laws:
        riffle_prod *= len(law)

    combos = _noise_combos(noise_laws)
    deck_law = {tuple(range(n)): F(1)}
    print(f"    uniform membership entropy log2(N!/prod n_j!) = "
          f"{float(log_uniform_mem):.6f} bits  ({uniform_mem} patterns)")
    print(f"    GSR entropy cap sum_i h_(n_i) = {float(gsr_cap):.6f} bits")
    print(f"    per-macro reach caps: riffle product = {riffle_prod}, "
          f"cell-fiber = {fiber}")
    all_ok = True
    for m in range(1, n_macros + 1):
        deck_law = apply_macro(deck_law, n, sizes, table, noise_laws, combos)
        mem_law = membership_law(deck_law, spans)
        h = entropy_bits(mem_law)
        supp = len(mem_law)
        tv_mem = tv_to_uniform(mem_law, uniform_mem)
        # caps: (i) membership entropy <= uniform membership entropy (a
        # projection never exceeds it); (ii) entropy accumulation H <= m*GSR
        # cap (data processing: the deck entropy grows by <= the riffle noise
        # per macro, and the membership entropy is a projection); (iii) for
        # the FIRST macro from the single ordered deck, the reach caps.
        cap_ok = h <= log_uniform_mem + Decimal("1e-20")
        accum_ok = h <= Decimal(m) * gsr_cap + Decimal("1e-20")
        reach_ok = (supp <= min(riffle_prod, fiber)) if m == 1 else True
        all_ok &= cap_ok and accum_ok and reach_ok
        print(f"    macro {m}: |deck supp|={len(deck_law)} |supp|={supp} "
              f"H={float(h):.6f}  H<=log-uniform-mem: {cap_ok}  "
              f"H<={m}*GSRcap({float(Decimal(m) * gsr_cap):.4f}): {accum_ok}  "
              f"macro-1 reach cap: {reach_ok}  TV(mem)={float(tv_mem):.6f}")
    print(f"    (C) all membership caps verified: {all_ok}")
    return mem_law


# ---------------------------------------------------------------- (D)
def probe_bound_comparison():
    print("\n(D) bound comparison: deck-support vs membership-fiber reach")
    for n, sizes, table in [(6, (3, 3), [[0, 3], [3, 0]]),
                            (6, (2, 2, 2), [[0, 1, 1], [1, 0, 1], [1, 1, 0]]),
                            (4, (2, 2), [[1, 1], [1, 1]])]:
        eps = F(1, 1000)
        # deck support: minimum riffles (pile-sized) to reach (1-eps)n!.
        # one macro = p within-pile riffles; per-macro support multiplier is
        # the product of the pile riffle supports.
        macro_support = 1
        for s in sizes:
            macro_support *= B.riffle_support(s)
        target = (1 - eps) * math.factorial(n)
        k = 0
        cur = 1
        while cur < target and k < 200:
            cur *= macro_support
            k += 1
        # membership: patterns to cover vs per-macro cell-fiber reach
        uniform_mem = math.factorial(n)
        for s in sizes:
            uniform_mem //= math.factorial(s)
        fiber = cell_fiber_bound(sizes, table)
        if fiber <= 1:
            mem_str = "NON-MIXING (fiber 1: membership never spreads)"
        else:
            # optimistic lower bound: assumes membership support grows by the
            # fiber each macro (fastest possible), so it UNDERestimates the
            # macros the membership accounting would need.
            mem_macros = math.ceil(math.log(uniform_mem) / math.log(fiber))
            mem_str = f"membership-fiber macros >= {mem_macros} (optimistic)"
        print(f"    N={n} sizes={sizes}: deck-support macros >= {k} "
              f"(macro support {macro_support}, target {float(target):.3g}); "
              f"{mem_str} [{uniform_mem} patterns]")


if __name__ == "__main__":
    probe_entropy_continuity()
    probe_entropy_dominated_by_support()
    probe_knapsack_comparison(500, F(1, 1000))
    probe_membership_accounting(6, (3, 3), [[0, 3], [3, 0]], 3)
    probe_membership_accounting(6, (2, 2, 2),
                                [[0, 1, 1], [1, 0, 1], [1, 1, 0]], 3)
    probe_membership_accounting(4, (2, 2), [[1, 1], [1, 1]], 2)
    probe_bound_comparison()