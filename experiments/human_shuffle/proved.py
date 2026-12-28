"""Plans and lower bounds that Lean has proved, at the prices of any profile.

They come from two places, and each comes with its proof as a Lean term (``proof``), for
:mod:`.lean_check`:

- ``catalogue.tsv``, written by Lean from the very list that ``catalogue_good``
  (``Shufflemath/HumanTime/Catalogue.lean``) is about; ``dev/human_shuffle_planner/export_catalogue.lean``
  gives its format.  Scripts are translated action by action and priced, and a lower bound is the
  cheapest pair of counts that meets the proved inequalities.
- any deck that fits in one hand (``AnswerOnePile.lean``, by the exact law of riffles) or in two
  (``AnswerTwoPiles.lean``), and lower bounds for every deck and hand.
"""
from __future__ import annotations

from fractions import Fraction as F
from functools import lru_cache
from itertools import count
from math import ceil, factorial
from pathlib import Path
from typing import List, NamedTuple, Optional, Tuple

from .actions import Action, PlanError, interpret
from .bounds import coin_passes, two_cut_tv_floor
from .cut_obstructions import allocation_splits
from .faulty import pile_tv as riffle_tv
from . import two_halves

PATH = Path(__file__).with_name("catalogue.tsv")

#: `sizeDependent` in `Headline.lean`, the profile with a dedicated size-dependent bound.
SIZE_DEPENDENT = {"riffle": "1 + s/10", "cut": "2 + min(k,s-k)/5", "stack": "1 + (s+t)/50", "move_chunk": "1 + s/30"}


class Entry(NamedTuple):
    cards: int
    cap: int
    eps: F
    sized: Optional[F]                      # least seconds at SIZE_DEPENDENT
    low: Tuple[Tuple[int, int, int], ...]   # (a, b, w): a passes + b cuts >= w
    script: str                             # actions on numbered slots


@lru_cache(maxsize=None)
def catalogue() -> Tuple[Entry, ...]:
    out = []
    for line in PATH.read_text().splitlines():
        cards, cap, eps, _, sized, low, script = line.split("\t")
        out.append(Entry(int(cards), int(cap), F(eps), None if sized == "-" else F(sized),
                         tuple(tuple(map(int, x.split(","))) for x in low.split(";")), script))
    return tuple(out)


def on_row(script: str, n: int) -> Tuple[Action, ...]:
    """A script on numbered slots as planner actions on the piles that are there, counted along the row.

    Lean charges a carry when a packet passes another pile; here that is a ``move``."""
    slots: List[int] = [0]      # occupied slots, in order
    size = {0: n}
    acts = []
    for word in script.split():
        kind, args = word[0], word[1:]
        if kind == "r":
            slot, times = map(int, args.split("*"))
            acts.append(Action("riffle", (slots.index(slot), times)))
            continue
        i, j, *k = map(int, args.split(","))
        at = slots.index(i)
        if kind == "c":
            if j < i or j in size or not 0 < k[0] < size[i]:
                raise PlanError(f"cannot translate {word}")
            size[i], size[j] = k[0], size[i] - k[0]
            slots = sorted([*slots, j])
            acts.append(Action("cut", (at, k[0])))
            if slots.index(j) != at + 1:
                acts.append(Action("move", (at + 1, slots.index(j))))
        else:
            under = slots.index(j)
            if abs(at - under) == 1:
                acts.append(Action("stack", (at, under)))
            elif under > at:
                acts += [Action("move", (under, at + 1)), Action("stack", (at, at + 1))]
            else:
                acts += [Action("move", (under, at)), Action("stack", (at - 1, at))]
            size[i] += size.pop(j)
            slots.remove(j)
    return tuple(acts)


@lru_cache(maxsize=None)
def _actions(entry: Entry) -> Tuple[Action, ...]:
    return on_row(entry.script, entry.cards)


class Plan(NamedTuple):
    seconds: F
    eps: F                      # proved distance
    actions: Tuple[Action, ...]
    note: str
    proof: str                  # of `steps.Works cap n eps prices seconds`


class Bound(NamedTuple):
    seconds: Optional[F]
    source: str
    proof: str = ""             # of `AtLeast cap n eps prices seconds`


EVAL = "(by decide +kernel)"
# the same for distances of riffles
_LAW = "FiniteDeck.rifflePassTV, FiniteDeck.localTVNum, FiniteDeck.labelFiberNum, Nat.choose_eq_descFactorial_div_factorial"
RIFFLES = f"(by simp only [{_LAW}]; decide +kernel)"
PHASES = f"(by simp only [PhaseBelow, phaseTV, phaseSlicedTV, slicedTV, secondOrder, {_LAW}]; decide +kernel)"


ENDS = ("(by simp only [SharpSwaps, aheadBound, meanSq, oddBound, oddDiff, secondOrder, "
        "jointTV, jointDiff, FiniteDeck.labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel)")


def _good(at: int) -> str:
    return f"(catalogue_good _ (List.getElem_mem (by decide : {at} < catalogue.length)))"


def _riffles(profile, n: int, eps: F) -> List[Plan]:
    """Riffling the whole deck, as often as the exact law asks."""
    if not 2 <= n <= profile.max_riffle_cards:
        return []
    m = next(m for m in count(1) if riffle_tv(n, m) <= eps)
    acts = (Action("riffle", (0, m)),)
    return [Plan(interpret(profile, acts, n, model="ideal").total_seconds, riffle_tv(n, m), acts,
                 f"Lean-proved plan for {n} cards: {m} riffles, exact distance (one_pile_works, Shufflemath/HumanTime/AnswerOnePile.lean)",
                 f"one_pile_works (by decide) (by decide) {RIFFLES} {EVAL}")]


def _halves(profile, n: int, eps: F) -> List[Plan]:
    """Riffle both halves, swap half of each, and so on."""
    cap = profile.max_riffle_cards
    if n <= cap:
        return []
    out = []

    def add(p, theorem: str, where: str, proof: str) -> None:
        acts = on_row(two_halves.script(p), n)
        try:
            cost = interpret(profile, acts, n, model="ideal").total_seconds
        except (PlanError, ValueError):
            return
        out.append(Plan(cost, p.bound, acts, f"Lean-proved plan for {n} cards in two halves ({theorem}, Shufflemath/HumanTime/{where}.lean)", proof))

    for p in two_halves.plans(n, cap, eps):
        first, *rest = [f"({a}, {b})" for a, b in p.riffles]
        e, *es = [f"({a}, {b})" for a, b in p.errors]
        script = f"(m := {p.top}) (k := {p.swap}) (r := {first}) (rs := [{', '.join(rest)}])"
        numbers = f"(v := {p.junction}) (e := {e}) (es := [{', '.join(es)}]) (L := [{', '.join(map(str, p.chains))}])"
        add(p, "two_piles_work", "AnswerTwoPiles",
            f"two_piles_work (2 ^ {p.bits}) {script}\n    {numbers}\n    (by decide) {EVAL} rfl\n    {PHASES}\n    {' '.join([EVAL] * 8)}")
    for p in two_halves.ends_plan(n, cap, eps):
        (a, _), b, (c, _) = p.riffles
        add(p, "sharp_swaps_work", "AnswerTwoPiles",
            f"sharp_swaps_work (m := {p.top}) (k := {p.swap}) (a := {a}) (b := ({b[0]}, {b[1]})) (c := {c})\n    "
            f"(l := {p.exchange})\n    {ENDS}\n    {' '.join([EVAL] * 6)}")
    return out


def _overlap(profile, n: int, eps: F) -> List[Plan]:
    """Riffle a full hand and rotate a smaller resting packet."""
    out = []
    for p in two_halves.overlap_plans(n, profile.max_riffle_cards, eps):
        acts = on_row(p.script(), n)
        try:
            run = interpret(profile, acts, n)
        except PlanError:
            continue
        proof = (f"overlap_work (m := {p.hand}) (a := {p.passes[0]}) (c := {p.passes[2]}) "
                 f"(t := {len(p.passes) - 2}) (v := {p.junction}) (z := {p.ideal}) (W := 2 ^ {p.bits})\n"
                 f"    (by decide) {EVAL} {EVAL}\n"
                 f"    (by simp only [slicedTV, secondOrder, {_LAW}]; decide +kernel)\n"
                 f"    {' '.join([EVAL] * 6)}")
        out.append(Plan(run.total_seconds, p.bound, acts,
                        f"Lean-proved plan for {n} cards with {p.rest} resting "
                        "(overlap_work, Shufflemath/HumanTime/AnswerOverlap.lean)", proof))
    return out


def proved_plan(profile, n: int, eps: F) -> Optional[Plan]:
    """Cheapest plan in Lean, or None."""
    found = _riffles(profile, n, eps) + _halves(profile, n, eps) + _overlap(profile, n, eps)
    for at, e in enumerate(catalogue()):
        if e.cards != n or e.cap > profile.max_riffle_cards or e.eps > eps:
            continue
        try:
            cost = interpret(profile, _actions(e), n, model="ideal").total_seconds
        except (PlanError, ValueError):     # not enough room, or an action without a price
            continue
        found.append(Plan(cost, e.eps, _actions(e), f"Lean-proved plan for {n} cards within {e.eps} (catalogue_good, Shufflemath/HumanTime/Catalogue.lean)",
                          f"{_good(at)}.works {' '.join([EVAL] * 6)}"))
    return min(found, key=lambda p: p.seconds, default=None)


def _least(low, riffle: F, handling: F) -> Tuple[F, int, int]:
    """Cheapest counts of passes and cuts that meet all of ``low``."""
    best, cuts = None, 0
    while best is None or cuts * handling < best[0]:
        need = [(a, w - b * cuts) for a, b, w in low]
        if all(a > 0 or w <= 0 for a, w in need):
            passes = max([0, *(-(-w // a) for a, w in need if a > 0)])
            cand = passes * riffle + cuts * handling, passes, cuts
            best = cand if best is None else min(best, cand)
        cuts += 1
    return best


@lru_cache(maxsize=None)
def _survivors(n: int, eps: F) -> Tuple[Tuple[int, int, Tuple[int, ...]], ...]:
    """``(v, b, ms)`` that meet the hypothesis of ``known_gaps``: more than ``b`` gaps riffled, counting ``v + 2`` for a cut."""
    left = []       # for q riffles: the least of m eps + (1 + 2^-q)^(n-1) / 2^(m+1), and its m
    out = []
    for v in range(n.bit_length() + 3):
        grow = (1 + F(1, 2 ** v)) ** (n - 1)
        value, m = n * eps + grow / 2 ** (n + 1), n
        while m and (less := (m - 1) * eps + grow / 2 ** m) <= value:
            value, m = less, m - 1
        left.append((value, m))
        tariff = [F(v + 2), *(F(2 ** (q - 1) * (v + 1 - q)) for q in range(1, v + 1))]
        allowance = sum(t * (1 - F(1, n) + x) for t, (x, _) in zip(tariff, left))
        b = ceil((v + 2) * (n - 1) - allowance) - 1
        if b >= 0:
            out.append((v, b, tuple(m for _, m in left)))
    return tuple(out)


def _known(cap: int, n: int, eps: F) -> List[Tuple[Tuple[int, int, int], str]]:
    """What Lean knows of every deck and hand (``Always`` in ``AnswerOnePile.lean``): ``(a, b, w)`` for w <= a passes + b cuts, and why."""
    out = []
    # Lean checks the strict exclusion for one fewer pass.
    passes = coin_passes(factorial(n), min(n, cap), eps)
    if passes:
        out.append(((1, 0, passes), f"known_support {passes - 1} {EVAL}"))
    cuts, proof = 0, ""
    if 0 < 2 * cap < n and eps < 1 - F(cap, n):
        # At least q+1 packets remain. The first k joins cannot supply
        # a final position. Strict inequalities matter at exact multiples.
        q = (n - 1) // cap
        k = ceil((1 - eps) * F(n, cap)) - 2
        cuts, proof = 2 * q + k + 1, f"known_cover {q} {k} (by decide) {EVAL} (by decide)"
    elif n in (99, 100) and cap <= 50 and eps <= F(381, 1000):
        cuts, proof = 5, "known_five (by decide) (by decide) (by norm_num)"
    elif 4 <= cap and 2 * cap <= n + 1 and eps <= F(1, 3):
        cuts, proof = 4, "known_four (by decide) (by decide) (by norm_num)"
    elif cap < n and n >= 5 and eps <= F(1, 3) and eps < two_cut_tv_floor(n, cap):
        cuts, proof = 3, f"known_three_set (by decide) (by decide) {EVAL} {EVAL}"
    elif cap < n and eps < F(1, n):
        cuts, proof = 3, "known_three (by decide) (by decide) (by norm_num)"
    elif cap < n and n >= 5 and eps <= F(1, 3):
        cuts, proof = 2, "known_two (by decide) (by decide) (by norm_num)"
    if 2 <= cap < n and (1 - eps) * n > 1:
        # Every position is marked. The witnesses count setup cuts and
        # subsequent joins separately, as in known_allocation.
        a = (n - 1) // cap
        b = allocation_splits(n, cap, n, ceil((1 - eps) * factorial(n)))
        if b and a + b > cuts:
            cuts, proof = a + b, f"known_allocation {a} {b} (by decide) {EVAL} (by decide) {EVAL}"
    if cuts:
        out.append(((0, 1, cuts), proof))
    if n <= cap:
        m = next(m for m in count() if riffle_tv(n, m) <= eps)
        out.append(((1, m, m), f"known_riffles (by decide) {RIFFLES}"))
    return out


def _by_counts(cap: int, n: int, eps: F, r: F, handling: F) -> List[Bound]:
    out = []
    known = _known(cap, n, eps)
    gaps = [((min(n, cap) - 1, v + 2, b + 1), f"known_gaps {v} {b} {list(ms)} (by decide) {EVAL}") for v, b, ms in _survivors(n, eps)]
    for extra in gaps or [None]:
        low = known + [extra] if extra else known
        if not low:
            continue
        seconds, passes, cuts = _least([x for x, _ in low], r, handling)
        proof = "(List.forall_mem_nil _)"
        for _, why in reversed(low):
            proof = f"(List.forall_mem_cons.mpr ⟨{why}, {proof}⟩)"
        out.append(Bound(seconds, f"Lean: {passes} passes, {cuts} cuts and stacks",
                         f"at_least (low := [{', '.join(str(x) for x, _ in low)}]) {-(-seconds // handling)} (by decide) {EVAL} {proof} {EVAL}"))
    return out


def _pass_floor(profile) -> Optional[F]:
    """Minimum price over legal riffle sizes, including intermediate sizes."""
    if "riffle" in profile.costs_constant:
        return profile.costs_constant["riffle"]
    if "riffle" not in profile.costs_formula or profile.max_riffle_cards < 2:
        return None
    try:
        return min(profile.cost("riffle", s=s) for s in range(2, profile.max_riffle_cards + 1))
    except (ValueError, ArithmeticError):
        # A formula valid on the printed piles may be undefined elsewhere.
        return None


def proved_lower(profile, n: int, eps: F) -> Bound:
    """Strongest available lower certificate for this profile and target."""
    prices = profile.costs_constant
    handling_fixed = all(k in prices for k in ("cut", "stack", "move_chunk"))
    sized = all(profile.costs_formula.get(k) == v for k, v in SIZE_DEPENDENT.items())
    cap = profile.max_riffle_cards
    rate = _pass_floor(profile) if handling_fixed else None
    found = []
    if rate is not None:
        handling = prices["cut"] + prices["stack"]
        if n >= 2:
            found.extend(_by_counts(cap, n, eps, rate, handling))
    for at, e in enumerate(catalogue()):
        if e.cards != n or e.cap < profile.max_riffle_cards or e.eps < eps:
            continue
        if rate is not None:
            seconds, passes, cuts = _least(e.low, rate, handling)
            found.append(Bound(seconds, f"Lean: {passes} passes, {cuts} cuts and stacks",
                               f"{_good(at)}.fastest {-(-seconds // handling)} {' '.join([EVAL] * 5)}"))
        elif sized and e.sized is not None:
            found.append(Bound(e.sized, "Lean: prices by size", f"{_good(at)}.fastest_sized {EVAL} {EVAL} rfl {EVAL}"))
    best = max(found, key=lambda b: b.seconds, default=Bound(None, "Lean has no lower bound for this deck at these prices"))
    if rate is None or "riffle" in prices or best.seconds is None:
        return best
    # The constant-price proof ignores carries. Lean checks the proposed
    # floor on the full hand range and transports that proof to prices.
    proof = (f"AtLeast.of_price_floor (ρ := ({rate})) (x := ({prices['cut']})) (y := ({prices['stack']})) "
             f"({best.proof}) {EVAL} (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) "
             f"(fun _ => (show (0 : ℚ) ≤ ({prices['move_chunk']}) by decide +kernel))")
    return Bound(best.seconds, f"{best.source}, at least {rate} s per riffle", proof)
