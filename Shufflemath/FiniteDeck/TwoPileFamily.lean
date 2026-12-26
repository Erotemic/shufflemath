module

public import Shufflemath.FiniteDeck.DeterministicCutCertificate
public import Shufflemath.FiniteDeck.RifflePassOptimality

-- Only what the results use; the full file is `Earlier/FiniteDeck/TwoPileFamily.lean`.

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

/-! ## The interleaving recursion -/

/-- The ideal-side interleaving `(idealPhase, cut)^j`, same recursion. -/
noncomputable def twoPileInterleaveIdeal (N : Nat) (n : Fin 2 → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin 2 → Nat)
    (cutK : FiniteKernel (Deck N) (Deck N)) : Nat → FiniteKernel (Deck N) (Deck N)
  | 0 => FiniteKernel.identity
  | j + 1 =>
      FiniteKernel.comp (twoPileInterleaveIdeal N n hsum t cutK j)
        (FiniteKernel.comp (pileIdealProtocol N 2 n hsum) cutK)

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

end Shufflemath.FiniteDeck
end
