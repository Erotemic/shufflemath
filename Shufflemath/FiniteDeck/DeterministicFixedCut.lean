module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiniteDeck.PhysicalProtocol

-- Only what the results use; the full file is `Earlier/FiniteDeck/DeterministicFixedCut.lean`.

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# Deterministic fixed-size cut/resplit (R1)

The R1 spec (`docs/planning/proof-strategies/2026-11-28-B-operational-shuffles-dealing-and-mixing.md`
§5) fixes the deterministic cross-pile operation: **not** a random subset oracle, but a
fixed position permutation swapping the fixed contiguous `k`-position blocks
`[m − k, m)` ↔ `[m, m + k)` across a two-pile split, with everything else fixed. The
concrete 99-card protocol is a **four-phase schedule** of local finite kernels separated
by three deterministic cuts, with the per-phase collision budget `1225/2^rL + 1176/2^rR`
and the ideal residual `q3` (the three-round constant of Gate 6).

This module lands, kernel- and arithmetic-side, what is concretely available in the repo:

* the ordered-deck execution map `fixedCutDeck` (a pure bijection on decks, `twoPileSwap`
  composed through each deck) and its exact laws: involution on decks, law-level involution,
  injectivity, uniform-law preservation, and TV invariance (a deterministic permutation
  injects no entropy);
* the concrete 99-card specialization `deterministicFixedCutKernel99`;
* the **costed four-phase protocol**: the two documented schedules (the minimal 187-riffle
  schedule `[(24,23),(24,23),(24,23),(23,23)]` and the uniform 188-riffle schedule
  `[(24,23),(24,23),(24,23),(24,23)]`) with exact-budget arithmetic
  (`fourPhaseCutBudget … < 1/1000`) and the explicit cost export
  (`3 * c_cut + 187 * c_riffle`).

The `q`-phase general statement (arbitrary cut sizes, pile pairs, arbitrary start decks)
and the ideal reset/cut law `U D_i H = Q_i U` are **not** fabricated here — that is the
genuinely missing Lean work (see docs/agent_handoff.md). The arithmetic layer below is
independent of that theorem and is a usable certificate for the protocol's budget.
-/

/-! ## 1. The ordered-deck deterministic fixed-size cut -/

/-- The deterministic fixed-size cut as an ordered-deck map: the deck obtained by
    applying the two-pile block-swap permutation to the deck. This is the exact
    `D_k` of the R1 spec (§5) — a fixed position permutation, not a random subset. -/
noncomputable def fixedCutDeck {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    Deck N → Deck N :=
  fun d => (twoPileSwap N m k hm hk0 hk1).trans d

/-- The swap permutation is an involution, so it is also its own symm. -/
theorem twoPileSwap_trans_self {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) :
    (twoPileSwap N m k hm hk0 hk1).trans (twoPileSwap N m k hm hk0 hk1) = Equiv.refl _ := by
  have hst : (twoPileSwap N m k hm hk0 hk1).symm = twoPileSwap N m k hm hk0 hk1 := by
    apply Equiv.ext
    intro v
    exact twoPileSwap_symm_eq N m k hm hk0 hk1 v
  have h1 : (twoPileSwap N m k hm hk0 hk1).trans (twoPileSwap N m k hm hk0 hk1).symm =
      Equiv.refl _ := Equiv.self_trans_symm _
  rw [hst] at h1
  exact h1

/-- **The deterministic cut is an involution on ordered decks** — executing the fixed
    block-swap twice restores the deck. This is the exact ordered-deck behavior of the cut;
    `twoPileSwap` itself stays deck-independent, so the involution does not depend on any
    start deck. -/
theorem fixedCutDeck_involutive {N m k : Nat} (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (d : Deck N) :
    fixedCutDeck hm hk0 hk1 (fixedCutDeck hm hk0 hk1 d) = d := by
  unfold fixedCutDeck
  rw [← Equiv.trans_assoc, twoPileSwap_trans_self hm hk0 hk1, Equiv.refl_trans]

end Shufflemath.FiniteDeck
