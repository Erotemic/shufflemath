import Shufflemath.FiniteDeck.BiasedHistories
import Shufflemath.FiniteDeck.BiasedRankLaw
import Shufflemath.Gate6F

open Shufflemath
open Shufflemath.FiniteDeck

/-!
# Typed acceptance consumer — obligation O1: biased independent histories

Binding obligation (goal `20261203162023-wiz03m` §4, finite-model
obligations; finish guide §4 "Biased independent histories"): composition and
collision proofs for biased independent label histories.  This consumer
**fails to compile against the current implementation** (the production module
`Shufflemath.FiniteDeck.BiasedHistories` does not exist yet).

Contract (from the finish guide §4, with the fair-case templates
`BinaryStableSort.comp_pullLaw`, `GSR.productLabelShuffle`,
`idealShuffle_comp`, `productLabels_pushforward_uniform`, and the union-bound
template `Gate6BadLabels` / `Gate6F.gsrPermutationLaw_tv_le_badLabels`):

* the newest-first lexicographic history product; a fresh per-position iid
  label vector pulled back through the current permutation is again product
  law *conditional on that permutation* (reindexing, `biasedLabels_mass`);
* per-card histories are **iid** with single-card law `∏_t p_t(h_t)`; the
  composition iterates the **actual stable sorts**, not independent fresh
  permutations of the original order;
* for a fixed pair of cards, the collision probability is
  `∏_t Σ_a p_t(a)²` by independence, **including zero-probability labels**;
* `TV ≤ bad mass ≤ min(1, choose(N,2) · ∏_t Σ_a p_t(a)²)`;
* do NOT reuse the refuted full-rank projected bound; empty histories give the
  identity; N = 0/1 are trivial; do not confuse the fair GSR target with the
  uniform full-permutation target.
-/

section Contract

variable {a : Nat} (ha : 0 < a)

/-- **O1 — multi-pass biased rank law.**  The rank law after T passes of
actual stable sorts with per-pass label laws `pList` (each normalized and
nonnegative).

`noncomputable` is a codegen annotation only: every `Dist` (= `StdSimplex`)
construction in the pinned Mathlib routes through noncomputable `Finsupp`
machinery, so no value of this type can be compiled; the type, value, and
contract are unchanged. -/
noncomputable example (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (hn : 0 < N) :
    Shufflemath.Dist (Equiv.Perm (Fin N)) :=
  biasedMultiRankLaw ha pList hp N hn

/-- **O1 — collision product.**  The pair-collision probability is the product
over passes of the per-pass coincidence mass `Σ_a p_t(a)²`. -/
example (pList : List (Fin a → Rat)) : Rat := biasedCollisionProd pList

/-- **O1 — composition identity.**  The multi-pass rank law obtained by
iterating the ACTUAL stable sorts equals the rank law of the iid history
product: per-card histories are iid with single-card law `∏_t p_t`, and the
fresh iid label vector pulled back through the current permutation is product
law conditional on that permutation. -/
theorem c_biased_histories_comp (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (hn : 0 < N) :
    biasedMultiRankLaw ha pList hp N hn =
      biasedHistoryRankLaw ha pList N hn :=
  biasedHistories_comp_pullLaw ha pList hp N hn

/-- **O1 — collision probability.**  For a fixed pair of cards, the
probability that their histories coincide in every pass is exactly the
collision product, including zero-probability labels. -/
theorem c_biasedCollision_prob (pList : List (Fin a → Rat)) :
    biasedPairCollisionProb pList = biasedCollisionProd pList :=
  biasedCollision_prob

/-- **O1 — TV bound by the collision union bound.** -/
theorem c_biasedRankLaw_tv_le_collision (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (hn : 0 < N) :
    Dist.tv (biasedMultiRankLaw ha pList hp N hn)
        (GSR.uniformDist (Equiv.Perm (Fin N))) ≤
      min (1 : Rat) ((N.choose 2 : Rat) * biasedCollisionProd pList) :=
  biasedRankLaw_tv_le_collision ha pList hp N hn

end Contract