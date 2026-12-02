module

public import Shufflemath.FiniteDeck.LocalEmbed
public import Shufflemath.Gate6F

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.PermutationLaw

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

end FiniteDeck
end Shufflemath
