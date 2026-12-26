module

public import Shufflemath.FiniteDeck.BinaryStableSort
public import Shufflemath.Gate6K1Capstone
public import Shufflemath.UniformFiber
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.FiniteDeck.PileTelescope

-- Only what the results use; the full file is `Earlier/FiniteDeck/PhysicalProtocol.lean`.

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.FiniteDeck
open Shufflemath.PermutationLaw
open Shufflemath.BinaryStableSort

/-!
# Physical arbitrary-pile protocol (orientation correction, §1 of the closure guide)

This file carries the **physical pullback orientation** of the arbitrary-pile
local shuffle.  The task guide (2026-12-02 closure after e1d29f5, §1.1) records a
real orientation bug in the earlier `pileFiniteNoise`/`pileFiniteKernel`: it pushed
the RANK law (`gsrPermutationLaw`, old position → new position) through the single-pile
embedding, while a stable-sort *applies* the inversion of the rank law.  The corrected
physical local law is `BinaryStableSort.pullLaw` (the inversion pushforward), made
total over empty piles by `localPull`.

* `localPull` — total pullback law; `s = 0` is the identity point mass (all
  permutations of `Fin 0` coincide); `a = 1` is the zero-riffle identity.
* `localPull_tv` — the row-TV bound `choose(s,2)/a`, transported from the rank law
  through inversion (`perm_inverse_tv`); the empty-pile case is a point-mass identity.
* `physicalPileNoise` / `physicalPileKernel` — the physical per-pile kernels through
  the single-pile deck action.  Empty piles are legal and give the identity kernel.
* `physicalPileNoise_zero` / `physicalPileKernel_zero` — empty-pile identities.
* `embedOneDeck_eval_subtype` / `embedOneDeck_not_block` / `embedOneDeck_mul` /
  `embedOneDeck_pow` / `embedOneDeck_identity_one` — the embedding homomorphism:
  one pointwise proof drives all the power algebra.
* `physicalPileNoise_compPow` / `physicalPileKernel_compPow` — the genuine binary-riffle
  execution identity: `t` sequential binary `2`-label pullback actions on pile `i`
  compose to the `2^t`-label pullback action (`powConv_pullLaw` + `convOfPow_map_comp`).
* `physicalRiffleList` / `physicalRiffleList_cost` / `physicalRiffleList_execution` —
  the actual costed list of binary-riffle operations, its cost, its execution.
* `physicalPileKernel_tv_le` / `physicalPileProtocol_tv_le_telescopeBound` — the
  per-pile row bound and the end-to-end telescope comparison.

No probability infrastructure is modified. Standard axioms only.
-/

variable {N p : Nat}

/-- Uniform law on a subsingleton type is the point mass at any of its elements. -/
theorem uniformDist_subsingleton_eq {α : Type*} [Fintype α] [Nonempty α] [Subsingleton α] (x : α) :
    GSR.uniformDist α = Dist.pointMass x := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro y
  show Dist.mass (GSR.uniformDist α) y = Dist.mass (Dist.pointMass x) y
  have hy : y = x := Subsingleton.elim y x
  have hcard : Fintype.card α = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨x, fun y => Subsingleton.elim y x⟩
  rw [GSR.mass_uniformDist, hcard]
  simp [hy]

/-- Pointwise evaluation on pile `i` of an enumerated position. -/
theorem embedOneDeck_eval_subtype (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (y : Fin (n i)) :
    embedOneDeck N p n hsum i σ (blockEnumeration N p n hsum i y).val =
      (blockEnumeration N p n hsum i (σ y)).val := by
  have hx := (blockEnumeration N p n hsum i y).property
  have heval := embedOneDeck_eval N p n hsum i σ (blockEnumeration N p n hsum i y).val i hx (rfl)
  have hsymm : (blockEnumeration N p n hsum i).symm
      ⟨(blockEnumeration N p n hsum i y).val, hx⟩ = y := by
    have hsub : (⟨(blockEnumeration N p n hsum i y).val, hx⟩ : {x : Fin N // x ∈ blockCap N p n i}) =
        blockEnumeration N p n hsum i y := by
      apply Subtype.ext
      rfl
    rw [hsub]
    exact Equiv.symm_apply_apply (blockEnumeration N p n hsum i) y
  rw [hsymm] at heval
  exact heval

/-- Pointwise invariance of the embedding on positions outside pile `i`. -/
theorem embedOneDeck_not_block (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (x : Fin N) (k : Fin p)
    (hk : k ≠ i) (hx : x ∈ blockCap N p n k) :
    embedOneDeck N p n hsum i σ x = x := by
  have happly := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => embedOneFamily N p n hsum i σ j) k x hx
  unfold embedOneDeck
  rw [happly]
  unfold embedOneFamily
  simp [hk]

/-- **The embedding homomorphism**: the single-pile embedding maps within-pile
multiplication to full-deck multiplication. -/
theorem embedOneDeck_mul (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a b : Equiv.Perm (Fin (n i))) :
    embedOneDeck N p n hsum i (a * b) =
      embedOneDeck N p n hsum i a * embedOneDeck N p n hsum i b := by
  apply Equiv.ext
  intro x
  obtain ⟨k, hx⟩ := (blockIsPartition N p n hsum).1 x
  by_cases hk : k = i
  · obtain rfl := hk.symm
    have hL : embedOneDeck N p n hsum i (a * b) x =
        (blockEnumeration N p n hsum i ((a * b) ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))).val :=
      embedOneDeck_eval N p n hsum i (a * b) x i hx rfl
    have hR : (embedOneDeck N p n hsum i a * embedOneDeck N p n hsum i b) x =
        (blockEnumeration N p n hsum i (a ((b ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))))).val := by
      rw [perm_mul_eq_trans_flip]
      rw [Equiv.trans_apply]
      rw [embedOneDeck_eval N p n hsum i b x i hx rfl]
      exact embedOneDeck_eval_subtype N p n hsum i a (b ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))
    rw [hL, hR]
    have hab : a * b = b.trans a := perm_mul_eq_trans_flip a b
    conv_lhs => rw [hab]
    rw [Equiv.trans_apply]
  · have h1 : ((embedOneDeck N p n hsum i (a * b))) x = x :=
      embedOneDeck_not_block N p n hsum i (a * b) x k hk hx
    have h2 : ((embedOneDeck N p n hsum i a * embedOneDeck N p n hsum i b)) x = x := by
      rw [perm_mul_eq_trans_flip]
      rw [Equiv.trans_apply]
      rw [embedOneDeck_not_block N p n hsum i b x k hk hx]
      rw [embedOneDeck_not_block N p n hsum i a x k hk hx]
    rw [h1, h2]

/-- The embedding hits the identity on the identity. -/
theorem embedOneDeck_identity_one (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) :
    embedOneDeck N p n hsum i (1 : Equiv.Perm (Fin (n i))) = 1 := by
  have h1 : (1 : Equiv.Perm (Fin (n i))) = Equiv.refl (Fin (n i)) := rfl
  rw [h1, embedOneDeck_id]
  rfl

end FiniteDeck
end Shufflemath
