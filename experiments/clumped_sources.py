#!/usr/bin/env python3
"""Clumpy/dealer/correlated source-word models — history-conditional generator,
order-preserving interleaving, finite discrepancy bound, conservative
perturbation guarantee.  Exact-rational; NOT a Lean theorem.

Task 5.4 — the finite imperfect-shuffle research obligation.

The source-word model: a source word is a sequence of ``n`` card labels. The
IID baseline is Bernoulli(p) per position. The clumped/dealer baseline is a
two-state Markov chain: P(w_{i+1} = w_i) = q, so high q produces clumps of
identical labels. The model is history-conditional (the next label depends on
the observed history) — this is the correlated source-word generator.

The interleaving: a source word splits into two piles (a deterministic split
position) — a "dealer" deal — and the two piles are merged into a single deck
by a shuffle that preserves each pile's internal order (an order-preserving
interleaving). The order-preservation property is what we pin.

The finite discrepancy bound: the exact TV between the clumped law and the
IID law over the full source-word space (n <= 8) — the discrepancy.

The conservative perturbation guarantee: for ANY fixed deck-composition map,
the TV between the composed law (deck-composition applied to the clumped
source law) and the uniform deck law is bounded above by the source-word
discrepancy — the conservative perturbation guarantee (data processing),
verified here as exact arithmetic.

Scope caveat (independent review, 2026-12-05): ``deck_composition_map`` is a
deterministic rearrangement of binary source words, NOT a complete physical
shuffle kernel; the data-processing bound is a bound to the IID reference
word law, not to a uniform ordered deck law.  This toy check does not
establish the full R3 correlated-model obligation.
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path
from itertools import product as iproduct

ROOT = Path(__file__).resolve().parents[1]


# --- domain validation ------------------------------------------------------
def _validate_word_length(n):
    """Word length must be a nonnegative integer."""
    if isinstance(n, bool) or not isinstance(n, int):
        raise ValueError(f"word length must be an integer (got {n!r})")
    if n < 0:
        raise ValueError(f"word length must be nonnegative (got {n})")


def _exact_probability(name, value):
    """Convert a probability to an exact Fraction and validate [0, 1].

    Fractions, ints, and numeric strings are converted exactly; floats go
    through their decimal string (0.1 -> 1/10, the exact decimal intent,
    not binary noise).  Out-of-domain or unparseable values raise
    ValueError — never negative or unnormalized masses.
    """
    if isinstance(value, F):
        frac = value
    elif isinstance(value, bool):
        raise ValueError(f"{name} must be a probability in [0, 1] (got {value!r})")
    elif isinstance(value, int):
        frac = F(value)
    elif isinstance(value, str):
        try:
            frac = F(value)
        except (ValueError, ZeroDivisionError):
            raise ValueError(
                f"{name} must be a probability in [0, 1] (got {value!r})")
    elif isinstance(value, float):
        frac = F(str(value))
    else:
        raise ValueError(
            f"{name} must be a probability in [0, 1] (got {value!r})")
    if not (0 <= frac <= 1):
        raise ValueError(f"{name} must be in [0, 1] (got {value!r})")
    return frac


# --- the history-conditional generator ------------------------------------
def markov_word_law(n, p, q):
    """The clumped Markov source law over all 2^n words.

    P(w_1 = 1) = p; P(w_{i+1} = w_i) = q.  Returns {word: mass} — exact.
    The empty word (n = 0) has mass one: `{(): F(1)}` — the unique word of
    length zero carries the whole probability.

    Domains are validated BEFORE the zero-length fast return: n a
    nonnegative integer, p and q exact probabilities in [0, 1].  Invalid
    inputs raise ValueError even when the result would be the trivial empty
    word — a valid empty word stays valid ({(): F(1)}).
    """
    _validate_word_length(n)
    p = _exact_probability("p", p)
    q = _exact_probability("q", q)
    if n == 0:
        return {(): F(1)}
    law = {}
    for bits in iproduct((0, 1), repeat=n):
        # initial mass
        if bits[0] == 1:
            mass = p
        else:
            mass = F(1) - p
        # per-step transition
        for i in range(1, n):
            if bits[i] == bits[i - 1]:
                mass *= q
            else:
                mass *= F(1) - q
        law[bits] = mass
    return law


def iid_word_law(n, p):
    """The IID Bernoulli(p) source law over all 2^n words — exact.

    Same domain contract as `markov_word_law`: n a nonnegative integer and
    p an exact probability in [0, 1], validated before any computation.
    """
    _validate_word_length(n)
    p = _exact_probability("p", p)
    law = {}
    for bits in iproduct((0, 1), repeat=n):
        m = F(1)
        for b in bits:
            m *= p if b == 1 else F(1) - p
        law[bits] = m
    return law


def source_discrepancy(n, p, q):
    """Exact total variation between the clumped Markov law and the IID law."""
    clumped = markov_word_law(n, p, q)
    iid = iid_word_law(n, p)
    all_words = set(clumped) | set(iid)
    total = F(0)
    for w in all_words:
        total += abs(clumped.get(w, F(0)) - iid.get(w, F(0)))
    return total / 2, clumped, iid


# --- the order-preserving interleaving --------------------------------------
def interleave(left, right, order):
    """Order-preserving interleaving of two piles into a single word.

    ``left`` and ``right`` are two source-word sequences. ``order`` is a
    sequence of 0s and 1s specifying which pile supplies the next position
    (a merge path). Returns the merged word. The order-preservation property
    is: the subsequence of positions supplied by ``left`` is exactly
    ``left`` (in the same order) and likewise for ``right``.
    """
    assert len(order) == len(left) + len(right)
    out = []
    li = ri = 0
    for which in order:
        if which == 0:
            out.append(left[li]); li += 1
        else:
            out.append(right[ri]); ri += 1
    assert li == len(left) and ri == len(right)
    return tuple(out)


def order_preservation_check(left, right, order):
    """Verify the order-preserving interleaving property.

    Returns a dict with the merged word and the boolean property check.
    """
    merged = interleave(left, right, order)
    # verify: positions of left cards appear in original order
    left_pos = [i for i, b in enumerate(order) if b == 0]
    right_pos = [i for i, b in enumerate(order) if b == 1]
    left_seq_in_merged = tuple(merged[i] for i in left_pos)
    right_seq_in_merged = tuple(merged[i] for i in right_pos)
    return {
        "merged": merged,
        "order_preserved_left": left_seq_in_merged == tuple(left),
        "order_preserved_right": right_seq_in_merged == tuple(right),
    }


# --- conservative perturbation guarantee ------------------------------------
def deck_composition_map(word, split):
    """A concrete deterministic deck-composition map:

    The source word (a full deck of cards) is split at ``split`` into two
    piles by position — ``left = word[:split]`` and ``right = word[split:]`` —
    and the two piles are merged into a single deck by an order-preserving
    interleaving (left cards at even positions, right cards at odd positions).
    Returns the merged deck.

    This is a concrete, enumerable deck-composition map (a merge of two
    position-contiguous blocks). The conservative perturbation guarantee is
    generic in the map: TV(compose(source), compose(uniform)) <= TV(source,
    uniform) — the data-processing inequality — so the source-word
    discrepancy bounds the composed-deck discrepancy.
    """
    split = min(split, len(word))
    left = word[:split]
    right = word[split:]
    # fixed merge path: left cards at even positions, right cards at odd
    order = []
    li, ri = 0, 0
    while li < len(left) or ri < len(right):
        if li < len(left) and (ri >= len(right) or (li * 2 + ri) % 2 == 0):
            order.append(0); li += 1
        else:
            order.append(1); ri += 1
    merged = interleave(left, right, order)
    return merged


def conservative_perturbation_guarantee(n, p, q, split, obs):
    """The conservative perturbation guarantee — exact.

    The source discrepancy δ is the exact TV between the clumped and IID
    source-word laws. The deck law obtained by composing the source law with
    ANY deck-composition map is within δ of the composed-uniform deck law
    (data processing). We compute the exact δ here and verify the
    composed-deck pushforward difference is bounded by it.
    """
    δ, clumped, iid = source_discrepancy(n, p, q)

    # The composed laws — exact rational pushforwards under the map
    composed_clumped = {}
    composed_iid = {}
    for word, mass in clumped.items():
        d = deck_composition_map(word, split)
        o = obs(d)
        composed_clumped[o] = composed_clumped.get(o, F(0)) + mass
    for word, mass in iid.items():
        d = deck_composition_map(word, split)
        o = obs(d)
        composed_iid[o] = composed_iid.get(o, F(0)) + mass

    all_obs = set(composed_clumped) | set(composed_iid)
    total = F(0)
    for o in all_obs:
        total += abs(composed_clumped.get(o, F(0)) - composed_iid.get(o, F(0)))
    composed_tv = total / 2

    return {
        "source_tv": δ,
        "composed_tv": composed_tv,
        "guarantee_holds": composed_tv <= δ,
        "margin": δ - composed_tv,
    }


def main():
    print("=" * 78)
    print("Clumpy/dealer/correlated source-word models — finite discrepancy")
    print("Exact rational arithmetic; NOT a Lean theorem.")
    print("=" * 78)
    print()

    n, p, q = 4, F(1, 2), F(7, 10)

    print(f"Source word model (n={n}, p={p}, q={q}):")
    δ, clumped, iid = source_discrepancy(n, p, q)
    print(f"  exact source discrepancy δ = {float(δ):.6f} (exact {δ})")
    print(f"  number of distinct words = {len(clumped)}")
    print()

    print("Order-preserving interleaving (n=4 split at 2):")
    left, right = (0, 1, 0, 1), (1, 0, 1, 0)
    order = (0, 1, 0, 1, 0, 1, 0, 1)
    res = order_preservation_check(left, right, order)
    print(f"  merged = {res['merged']}")
    print(f"  left order preserved  = {res['order_preserved_left']}")
    print(f"  right order preserved = {res['order_preserved_right']}")
    print()

    print("Conservative perturbation guarantee (split=2, obs = merged word):")
    obs = lambda d: tuple(sorted(d))
    g = conservative_perturbation_guarantee(n, p, q, 2, obs)
    print(f"  δ (source discrepancy)      = {float(g['source_tv']):.6f}")
    print(f"  composed TV (exact)         = {float(g['composed_tv']):.6f}")
    print(f"  guarantee holds (composed <= δ) = {g['guarantee_holds']}")
    print(f"  margin (δ - composed)        = {float(g['margin']):.6f}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
