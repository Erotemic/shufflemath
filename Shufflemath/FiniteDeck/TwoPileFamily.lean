module

public import Shufflemath.FiniteDeck.DeterministicFamily99
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# The general two-pile family descent: `j` riffle phases interleaved with a
cut, for every `N` and every split

This module generalizes the hand-written four-phase descent of
`DeterministicFamily99.deterministic99Family148_physical_vs_ideal_tv_le` into
an induction over the number of phases, parameterized by

- the deck size `N` and a two-pile split `n : Fin 2 → Nat` with `∑ n = N`,
- the per-pile riffle depths `t : Fin 2 → Nat` (physical phase = riffles at
  `2 ^ t i` labels),
- an arbitrary interleaved cut kernel `cutK` together with its TV-invariance
  hypothesis (any injective deterministic kernel qualifies — the headline
  instantiations use fixed cuts and block-swap routes).

The two mathematical steps are exactly those of the 99 certificate, extracted
and generalized:

1. **Phase step** (`twoPilePhaseStep`): one physical phase plus one ideal
   phase moves TV by at most the exact telescope `pileTelescopeBoundExact 2 n t`
   (triangle inequality + the exact per-row telescope
   `physicalPileProtocol_tv_le_telescopeBoundExact_powerTwo` + Dobrushin
   contraction of the ideal phase).
2. **Cut step**: a TV-invariant cut kernel preserves TV between two input laws.

Iterating them gives `twoPileInterleave_tv_le`: the `j`-fold interleaving
`(phase, cut)^j` is within `j * pileTelescopeBoundExact 2 n t` of the ideal
interleaving, and the `j + 1`-phase family protocol (interleaving followed by
a final phase) is within `(j + 1) * pileTelescopeBoundExact 2 n t`.  Combining
with an ideal-leg certificate (the exchange-chain bridge
`TwoPileExchangeBridge.two_pile_physical_exchange_chain_tv_eq_exchangeChainTV`
plus the pinned `exchangeChainTV` scalars) yields the full family TV bound
`q_X + (j + 1) * telescope < ε` for each headline row.
-/

/-- The physical phase kernel of a two-pile family: each pile riffled
`2 ^ t i` times (the exact-label form of `physicalRiffleList`). -/
noncomputable def twoPilePhaseKernel (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat) : FiniteKernel (Deck N) (Deck N) :=
  physicalPileProtocol N 2 n hsum (fun i => 2 ^ t i) (fun i => by positivity)

/-- **Phase step (general form)**: applying one physical phase to `m1` and one
ideal phase to `m2` changes TV by at most the exact telescope
`pileTelescopeBoundExact 2 n t`.  This is the `hphase` step of
`deterministic99Family148_physical_vs_ideal_tv_le`, generalized from
`(N, n, t) = (99, twoPileCap99, family99PhaseCounts)` to arbitrary `N`,
split and depths. -/
theorem twoPilePhaseStep (N : Nat) (n : Fin 2 → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin 2 → Nat) (hn : ∀ i, 0 < n i) (m1 m2 : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply m1 (twoPilePhaseKernel N n hsum t))
        (FiniteKernel.apply m2 (pileIdealProtocol N 2 n hsum))
      ≤ pileTelescopeBoundExact 2 n t + Dist.tv m1 m2 := by
  have htri := Dist.tv_triangle
    (FiniteKernel.apply m1 (twoPilePhaseKernel N n hsum t))
    (FiniteKernel.apply m1 (pileIdealProtocol N 2 n hsum))
    (FiniteKernel.apply m2 (pileIdealProtocol N 2 n hsum))
  have hrow := physicalPileProtocol_tv_le_telescopeBoundExact_powerTwo
    N 2 n hsum t hn m1
  have hcon : Dist.tv
      (FiniteKernel.apply m1 (pileIdealProtocol N 2 n hsum))
      (FiniteKernel.apply m2 (pileIdealProtocol N 2 n hsum))
      ≤ Dist.tv m1 m2 := by
    have h := Dobrushin.dobrushin_contraction (pileIdealProtocol N 2 n hsum) m1 m2
    have h1 : Dobrushin.dobrushinCoeff (pileIdealProtocol N 2 n hsum) ≤ 1 :=
      Dobrushin.dobrushinCoeff_le_one _
    have h2 : 0 ≤ Dist.tv m1 m2 := Dist.tv_nonneg _ _
    calc Dist.tv (FiniteKernel.apply m1 (pileIdealProtocol N 2 n hsum))
          (FiniteKernel.apply m2 (pileIdealProtocol N 2 n hsum))
        ≤ Dobrushin.dobrushinCoeff (pileIdealProtocol N 2 n hsum) * Dist.tv m1 m2 := h
      _ ≤ 1 * Dist.tv m1 m2 := mul_le_mul_of_nonneg_right h1 h2
      _ = Dist.tv m1 m2 := by ring
  exact le_trans htri (add_le_add hrow hcon)

/-! ## The interleaving recursion -/

/-- The `j`-fold interleaving `(phase, cut)^j` as a kernel, built so that the
trailing kernel is the cut (exposing the cut step for the induction):
`twoPileInterleave 0 = id` and
`twoPileInterleave (j + 1) = twoPileInterleave j` then phase then cut. -/
noncomputable def twoPileInterleave (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) : Nat → FiniteKernel (Deck N) (Deck N)
  | 0 => FiniteKernel.identity
  | j + 1 =>
      FiniteKernel.comp (twoPileInterleave N n hsum t cutK j)
        (FiniteKernel.comp (twoPilePhaseKernel N n hsum t) cutK)

/-- The ideal-side interleaving `(idealPhase, cut)^j`, same recursion. -/
noncomputable def twoPileInterleaveIdeal (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) : Nat → FiniteKernel (Deck N) (Deck N)
  | 0 => FiniteKernel.identity
  | j + 1 =>
      FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
        (FiniteKernel.comp (pileIdealProtocol N 2 n hsum) cutK)

theorem twoPileInterleave_zero (N : Nat) (n : Fin 2 → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin 2 → Nat) (cutK : FiniteKernel (Deck N) (Deck N)) :
    twoPileInterleave N n hsum t cutK 0 = FiniteKernel.identity := rfl

theorem twoPileInterleave_succ (N : Nat) (n : Fin 2 → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin 2 → Nat) (cutK : FiniteKernel (Deck N) (Deck N)) (j : Nat) :
    twoPileInterleave N n hsum t cutK (j + 1) =
      FiniteKernel.comp (twoPileInterleave N n hsum t cutK j)
        (FiniteKernel.comp (twoPilePhaseKernel N n hsum t) cutK) := rfl

theorem twoPileInterleaveIdeal_zero (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) :
    twoPileInterleaveIdeal N n hsum t cutK 0 = FiniteKernel.identity := rfl

theorem twoPileInterleaveIdeal_succ (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) (j : Nat) :
    twoPileInterleaveIdeal N n hsum t cutK (j + 1) =
      FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
        (FiniteKernel.comp (pileIdealProtocol N 2 n hsum) cutK) := rfl

/-- **General two-pile family descent**: the `j`-fold interleaving
`(physical phase, cut)^j` from any start law is within
`j * pileTelescopeBoundExact 2 n t` of the ideal interleaving
`(ideal phase, cut)^j`.  Induction on `j`: the base case is `tv μ μ = 0`;
the step peels the trailing cut by TV-invariance, applies the phase step, and
adds the inductive hypothesis. -/
theorem twoPileInterleave_tv_le (N : Nat) (n : Fin 2 → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin 2 → Nat) (hn : ∀ i, 0 < n i)
    (cutK : FiniteKernel (Deck N) (Deck N))
    (hcut : ∀ (m1 m2 : Dist (Deck N)),
      Dist.tv (FiniteKernel.apply m1 cutK) (FiniteKernel.apply m2 cutK) = Dist.tv m1 m2)
    (j : Nat) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (twoPileInterleave N n hsum t cutK j))
        (FiniteKernel.apply μ (twoPileInterleaveIdeal N n hsum t cutK j))
      ≤ (j : Rat) * pileTelescopeBoundExact 2 n t := by
  induction j with
  | zero =>
      rw [twoPileInterleave_zero, twoPileInterleaveIdeal_zero,
        FiniteKernel.apply_id_left, Dist.tv_self, Nat.cast_zero, zero_mul]
  | succ j ih =>
      have h1 : FiniteKernel.apply μ
          (twoPileInterleave N n hsum t cutK (j + 1)) =
          FiniteKernel.apply
            (FiniteKernel.apply (FiniteKernel.apply μ
              (twoPileInterleave N n hsum t cutK j))
              (twoPilePhaseKernel N n hsum t))
            cutK := by
        rw [twoPileInterleave_succ, ← FiniteKernel.apply_comp,
          ← FiniteKernel.apply_comp]
      have h2 : FiniteKernel.apply μ
          (twoPileInterleaveIdeal N n hsum t cutK (j + 1)) =
          FiniteKernel.apply
            (FiniteKernel.apply (FiniteKernel.apply μ
              (twoPileInterleaveIdeal N n hsum t cutK j))
              (pileIdealProtocol N 2 n hsum))
            cutK := by
        rw [twoPileInterleaveIdeal_succ, ← FiniteKernel.apply_comp,
          ← FiniteKernel.apply_comp]
      rw [h1, h2, hcut]
      have hph := twoPilePhaseStep N n hsum t hn
        (FiniteKernel.apply μ (twoPileInterleave N n hsum t cutK j))
        (FiniteKernel.apply μ (twoPileInterleaveIdeal N n hsum t cutK j))
      have hcast : ((j + 1 : Nat) : Rat) * pileTelescopeBoundExact 2 n t =
          pileTelescopeBoundExact 2 n t + (j : Rat) * pileTelescopeBoundExact 2 n t := by
        push_cast
        ring
      rw [hcast]
      exact hph.trans (add_le_add (le_refl _) ih)

/-! ## The `(j + 1)`-phase family protocol -/

/-- **The general `(j + 1)`-phase two-pile family bound**: the family protocol
— `j` interleaved `(phase, cut)` pairs followed by a final phase — from any
start law is within `(j + 1) * pileTelescopeBoundExact 2 n t` of the ideal
family.  This is the bound shape of `deterministic99Family148_physical_vs_ideal_tv_le`
(for `j = 3`, `N = 99`, `(n, t) = (twoPileCap99, family99PhaseCounts)`), for
every `N`, split, depths and TV-invariant cut. -/
theorem twoPileFamily_phases_tv_le (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat) (hn : ∀ i, 0 < n i)
    (cutK : FiniteKernel (Deck N) (Deck N))
    (hcut : ∀ (m1 m2 : Dist (Deck N)),
      Dist.tv (FiniteKernel.apply m1 cutK) (FiniteKernel.apply m2 cutK) = Dist.tv m1 m2)
    (j : Nat) (μ : Dist (Deck N)) :
    Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply μ (twoPileInterleave N n hsum t cutK j))
        (twoPilePhaseKernel N n hsum t))
      (FiniteKernel.apply
        (FiniteKernel.apply μ (twoPileInterleaveIdeal N n hsum t cutK j))
        (pileIdealProtocol N 2 n hsum))
      ≤ ((j + 1 : Nat) : Rat) * pileTelescopeBoundExact 2 n t := by
  have hph := twoPilePhaseStep N n hsum t hn
    (FiniteKernel.apply μ (twoPileInterleave N n hsum t cutK j))
    (FiniteKernel.apply μ (twoPileInterleaveIdeal N n hsum t cutK j))
  have hiv := twoPileInterleave_tv_le N n hsum t hn cutK hcut j μ
  have hcast : ((j + 1 : Nat) : Rat) * pileTelescopeBoundExact 2 n t =
      pileTelescopeBoundExact 2 n t + (j : Rat) * pileTelescopeBoundExact 2 n t := by
    push_cast
    ring
  rw [hcast]
  exact hph.trans (add_le_add (le_refl _) hiv)

/-! ## Validation instantiation: the certified N = 99 four-phase bound -/

/-- **Validation instantiation (N = 99, four phases).**  The general
`(j + 1)`-phase family descent at `j = 3`, split `twoPileCap99 = (50, 49)`
and depths `family99PhaseCounts = (19, 18)`, reproduces the bound shape of
the certified 148-riffle family protocol
`deterministic99Family148_physical_vs_ideal_tv_le` — the same
`4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts` budget —
from the same ingredients (exact per-row telescope + Dobrushin contraction +
fixed-cut TV-invariance), now through the general induction instead of the
hand-written four-step calc. -/
theorem family99_fourPhase_via_general (μ : Dist (Deck 99)) :
    Dist.tv
      (FiniteKernel.apply
        (FiniteKernel.apply μ
          (twoPileInterleave 99 twoPileCap99 twoPileCap99_sum family99PhaseCounts
            (deterministicFixedCutKernel99 25 (by decide) (by decide)) 3))
        (twoPilePhaseKernel 99 twoPileCap99 twoPileCap99_sum family99PhaseCounts))
      (FiniteKernel.apply
        (FiniteKernel.apply μ
          (twoPileInterleaveIdeal 99 twoPileCap99 twoPileCap99_sum family99PhaseCounts
            (deterministicFixedCutKernel99 25 (by decide) (by decide)) 3))
        (pileIdealProtocol 99 2 twoPileCap99 twoPileCap99_sum))
      ≤ 4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts := by
  have hcut : ∀ (m1 m2 : Dist (Deck 99)),
      Dist.tv
        (FiniteKernel.apply m1 (deterministicFixedCutKernel99 25 (by decide) (by decide)))
        (FiniteKernel.apply m2 (deterministicFixedCutKernel99 25 (by decide) (by decide)))
        = Dist.tv m1 m2 := by
    intro m n
    simp only [deterministicFixedCutKernel99, deterministicCutKernel]
    rw [FiniteKernel.apply_deterministic_eq_map, FiniteKernel.apply_deterministic_eq_map]
    exact Dist.tv_map_eq_injective m n
      (fixedCutDeck (by norm_num) (by decide) (by decide))
      (fixedCutDeck_injective (by norm_num) (by decide) (by decide))
  have h := twoPileFamily_phases_tv_le 99 twoPileCap99 twoPileCap99_sum
    family99PhaseCounts twoPileCap99_pos
    (deterministicFixedCutKernel99 25 (by decide) (by decide)) hcut 3 μ
  have hcast :
      ((3 + 1 : Nat) : Rat) * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts
        = 4 * pileTelescopeBoundExact 2 twoPileCap99 family99PhaseCounts := by
    norm_num
  rw [hcast] at h
  exact h

end Shufflemath.FiniteDeck
end