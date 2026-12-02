module

public import Shufflemath.FiniteDeck.LocalEmbed
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.Gate6F

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.PermutationLaw

/-- The per-pile finite noise law: the per-pile GSR law pushed through the embedding. -/
noncomputable def pileFiniteNoise (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hn : 0 < n i) : Shufflemath.Dist (Deck N) :=
  (gsrPermutationLaw (n i) a ha hn).map (fun q => embedOneDeck N p n hsum i q)

/-- The per-pile ideal noise law: the uniform per-pile law pushed through the embedding. -/
noncomputable def pileIdealNoise (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) : Shufflemath.Dist (Deck N) :=
  (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map (fun q => embedOneDeck N p n hsum i q)

/-- The per-pile finite row kernel: the actual per-pile local law through the deck action. -/
noncomputable def pileFiniteKernel (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hn : 0 < n i) :
    Shufflemath.FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (pileFiniteNoise N p n hsum i a ha hn)

/-- The per-pile ideal row kernel: the ideal reset through the same action. -/
noncomputable def pileIdealKernel (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) : Shufflemath.FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (pileIdealNoise N p n hsum i)

/-- **Deck-level per-pile row bound**: pushing the per-pile finite GSR law through
the single-pile embedding leaves the total variation invariant (the embedding is
a deck equiv, hence injective in `q` by the reflection lemma), so the deck-level
distance between the pushed-forward finite law and the pushed-forward uniform
law is the per-pile GSR-uniform TV.  With `a = 2 ^ t_i` this is the per-pile row
bound `choose(n_i, 2) / 2 ^ t_i`. -/
theorem embedOneDeck_row_tv_le (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hn : 0 < n i) :
    Dist.tv ((gsrPermutationLaw (n i) a ha hn).map (fun q => embedOneDeck N p n hsum i q))
        ((GSR.uniformDist (Equiv.Perm (Fin (n i)))).map (fun q => embedOneDeck N p n hsum i q)) ≤
      (n i).choose 2 / a := by
  have hinj : Function.Injective (fun q => embedOneDeck N p n hsum i q) := by
    intro σ1 σ2 h
    exact embedOneDeck_injective_perm N p n hsum i σ1 σ2 h
  rw [Dist.tv_map_eq_injective _ _ _ hinj]
  exact gsrPermutationLaw_tv_bound (n i) a ha hn

/-- **The per-pile kernel row bound** — the contract the telescope consumes:
for the actual per-pile finite row kernel and the ideal reset kernel, every
deck row of the actual is within `choose(n_i, 2)/a` of the corresponding ideal row. -/
theorem pileFiniteKernel_tv_le (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hn : 0 < n i) (d : Deck N) :
    Dist.tv ((pileFiniteKernel N p n hsum i a ha hn) d) ((pileIdealKernel N p n hsum i) d) ≤
      (n i).choose 2 / a := by
  unfold pileFiniteKernel pileIdealKernel
  rw [permutationActionKernel_eq_map, permutationActionKernel_eq_map]
  have h1 : Dist.tv
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileFiniteNoise N p n hsum i a ha hn))
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileIdealNoise N p n hsum i))
      ≤ (pileFiniteNoise N p n hsum i a ha hn).tv (pileIdealNoise N p n hsum i) :=
    Dist.tv_map_contraction _ _ _
  have h2 : (pileFiniteNoise N p n hsum i a ha hn).tv (pileIdealNoise N p n hsum i)
      ≤ (n i).choose 2 / a :=
    embedOneDeck_row_tv_le N p n hsum i a ha hn
  exact le_trans h1 h2

end FiniteDeck
end Shufflemath
