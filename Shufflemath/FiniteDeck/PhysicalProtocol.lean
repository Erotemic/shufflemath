module

public import Shufflemath.FiniteDeck.EmbedRowBound
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Shufflemath.FiniteDeck.LocalEmbed
public import Shufflemath.FiniteDeck.ActionConvolution
public import Shufflemath.Gate6K1Bridges
public import Shufflemath.FiniteDeck.PileTelescope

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

/-- **Total pullback law**: for `s > 0` the stable-sort pullback law; for `s = 0`,
the point mass at the identity (the unique deck of the empty pile). -/
noncomputable def localPull (s a : Nat) (ha : 0 < a) : Dist (Equiv.Perm (Fin s)) :=
  if hs : 0 < s then BinaryStableSort.pullLaw s a ha hs
  else Dist.pointMass (Equiv.refl (Fin s))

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

/-- Empty-pile law is the identity point mass. -/
theorem localPull_zero (a : Nat) (ha : 0 < a) :
    localPull 0 a ha = Dist.pointMass (Equiv.refl (Fin 0)) := by
  unfold localPull
  simp

/-- Zero-riffle: the `a = 1` law is the identity point mass (for every `s`). -/
theorem localPull_a1 (s : Nat) (hs : 0 < s) :
    localPull s 1 (by norm_num : (0:Nat) < 1) = Dist.pointMass (Equiv.refl (Fin s)) := by
  unfold localPull
  simp [hs]
  rw [BinaryStableSort.pullLaw_a1]

/-- **Row-TV bound for the total pullback law**: `TV(localPull s a, uniform) ≤ choose(s,2)/a`. -/
theorem localPull_tv (s a : Nat) (ha : 0 < a) :
    Dist.tv (localPull s a ha) (GSR.uniformDist (Equiv.Perm (Fin s))) ≤
      ((s).choose 2 : Rat) / a := by
  by_cases hs : 0 < s
  · unfold localPull
    simp [hs]
    unfold BinaryStableSort.pullLaw
    rw [perm_inverse_tv]
    exact gsrPermutationLaw_tv_bound s a ha hs
  · have hs0 : s = 0 := by omega
    subst hs0
    have h1 : localPull 0 a ha = Dist.pointMass (Equiv.refl (Fin 0)) := localPull_zero a ha
    have h2 : GSR.uniformDist (Equiv.Perm (Fin 0)) = Dist.pointMass (Equiv.refl (Fin 0)) :=
      uniformDist_subsingleton_eq (Equiv.refl (Fin 0))
    rw [h1, h2]
    rw [Dist.tv_self]
    simp [Nat.choose]

/-- The physical per-pile noise law: the total pullback law pushed through the
embedding. -/
noncomputable def physicalPileNoise (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) : Dist (Deck N) :=
  (localPull (n i) a ha).map (fun q => embedOneDeck N p n hsum i q)

/-- The physical per-pile row kernel. -/
noncomputable def physicalPileKernel (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) : FiniteKernel (Deck N) (Deck N) :=
  permutationActionKernel (physicalPileNoise N p n hsum i a ha)

/-- Empty-pile noise law is the identity deck point mass (`embedOneDeck` is
the identity on a zero-count pile). -/
theorem physicalPileNoise_zero (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hi : n i = 0) :
    physicalPileNoise N p n hsum i a ha = Dist.pointMass (Equiv.refl (Fin N)) := by
  unfold physicalPileNoise
  unfold localPull
  simp [hi, Dist.pointMass, Convexity.StdSimplex.map_single, embedOneDeck_id]

/-- Empty-pile kernel is the identity kernel. -/
theorem physicalPileKernel_zero (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hi : n i = 0) :
    physicalPileKernel N p n hsum i a ha = FiniteKernel.identity := by
  unfold physicalPileKernel
  rw [physicalPileNoise_zero N p n hsum i a ha hi]
  show permutationActionKernel (Dist.pointMass (Equiv.refl (Fin N))) = FiniteKernel.identity
  funext d
  show (Convexity.StdSimplex.single (Equiv.refl (Fin N))).map (fun p => Equiv.trans p d) =
      Dist.pointMass d
  rw [Convexity.StdSimplex.map_single, Equiv.refl_trans]
  rfl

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

/-- The embedding preserves within-pile powers. -/
theorem embedOneDeck_pow (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (σ : Equiv.Perm (Fin (n i))) (t : Nat) :
    embedOneDeck N p n hsum i (σ ^ t) = (embedOneDeck N p n hsum i σ) ^ t := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    have h1 : (1 : Equiv.Perm (Fin (n i))) = Equiv.refl (Fin (n i)) := rfl
    rw [h1, embedOneDeck_id]
    rfl
  | succ t ih =>
    rw [pow_succ]
    rw [embedOneDeck_mul, ih]
    rw [pow_succ]

/-- The embedding hits the identity on the identity. -/
theorem embedOneDeck_identity_one (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) :
    embedOneDeck N p n hsum i (1 : Equiv.Perm (Fin (n i))) = 1 := by
  have h1 : (1 : Equiv.Perm (Fin (n i))) = Equiv.refl (Fin (n i)) := rfl
  rw [h1, embedOneDeck_id]
  rfl

/-- The noise-level binary-riffle composition identity: the `t`-fold convolution
power of the embedded `2`-label pullback law is the `2^t`-label embedded pullback law. -/
theorem physicalPileNoise_compPow (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (t : Nat) (hs : 0 < n i) :
    FiniteDeck.powConv (physicalPileNoise N p n hsum i 2 (by decide : 0 < 2)) t =
      physicalPileNoise N p n hsum i (2 ^ t) (pow_pos (by decide : 0 < 2) t) := by
  unfold physicalPileNoise
  have hlocalPull : localPull (n i) 2 (by decide : 0 < 2) =
      BinaryStableSort.pullLaw (n i) 2 (by decide : 0 < 2) hs := by
    unfold localPull
    simp [hs]
  rw [hlocalPull]
  have hf : ∀ a b : Equiv.Perm (Fin (n i)),
      (fun q => embedOneDeck N p n hsum i q) (a * b) =
        (fun q => embedOneDeck N p n hsum i q) a * (fun q => embedOneDeck N p n hsum i q) b := by
    intro a b
    exact embedOneDeck_mul N p n hsum i a b
  have hf1 : (fun q => embedOneDeck N p n hsum i q) 1 = 1 := by
    show embedOneDeck N p n hsum i (1 : Equiv.Perm (Fin (n i))) = 1
    exact embedOneDeck_identity_one N p n hsum i
  have hconv : FiniteDeck.powConv
      ((BinaryStableSort.pullLaw (n i) 2 (by decide : 0 < 2) hs).map
        (fun q => embedOneDeck N p n hsum i q)) t =
      (FiniteDeck.convOfPow (BinaryStableSort.pullLaw (n i) 2 (by decide : 0 < 2) hs) t).map
        (fun q => embedOneDeck N p n hsum i q) := by
    exact convOfPow_map_comp (fun q => embedOneDeck N p n hsum i q) hf hf1 _ t
  rw [hconv]
  have hconv2 : FiniteDeck.convOfPow (BinaryStableSort.pullLaw (n i) 2 (by decide : 0 < 2) hs) t =
      FiniteDeck.powConv (BinaryStableSort.pullLaw (n i) 2 (by decide : 0 < 2) hs) t := rfl
  rw [hconv2, BinaryStableSort.powConv_pullLaw]
  have hlocalPull2 : localPull (n i) (2 ^ t) (pow_pos (by decide : 0 < 2) t) =
      BinaryStableSort.pullLaw (n i) (2 ^ t) (by positivity : (0:Nat) < 2 ^ t) hs := by
    unfold localPull
    simp [hs]
  rw [hlocalPull2]

/-- **The genuine binary-riffle execution identity**: `t` sequential physical
binary-riffle actions on pile `i` compose to the single `2^t`-label pullback action. -/
theorem physicalPileKernel_compPow (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (t : Nat) :
    FiniteKernel.compPow (physicalPileKernel N p n hsum i 2 (by decide : 0 < 2)) t =
      physicalPileKernel N p n hsum i (2 ^ t) (pow_pos (by decide : 0 < 2) t) := by
  by_cases hs : 0 < n i
  · unfold physicalPileKernel
    rw [compPow_pak_eq_pak_powConv]
    rw [physicalPileNoise_compPow N p n hsum i t hs]
  · have hs0 : n i = 0 := by omega
    have hident : FiniteKernel.compPow (FiniteKernel.identity : FiniteKernel (Deck N) (Deck N)) t =
        FiniteKernel.identity := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [FiniteKernel.compPow_succ, ih, FiniteKernel.comp_id_left]
    rw [physicalPileKernel_zero N p n hsum i 2 (by decide : 0 < 2) hs0]
    rw [hident]
    rw [physicalPileKernel_zero N p n hsum i (2 ^ t) (pow_pos (by decide : 0 < 2) t) hs0]

/-- The physical per-pile protocol: the chain of per-pile physical kernels. -/
noncomputable def physicalPileProtocol (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (a : Fin p → Nat) (ha : ∀ i, 0 < a i) : FiniteKernel (Deck N) (Deck N) :=
  pileCompKernels ((List.finRange p).map fun i => physicalPileKernel N p n hsum i (a i) (ha i))

/-- **Per-pile row bound**: the physical row is within `choose(n_i, 2)/a` of the ideal row. -/
theorem physicalPileKernel_tv_le (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (d : Deck N) :
    Dist.tv ((physicalPileKernel N p n hsum i a ha) d) ((pileIdealKernel N p n hsum i) d) ≤
      ((n i).choose 2 : Rat) / a := by
  unfold physicalPileKernel pileIdealKernel
  rw [permutationActionKernel_eq_map, permutationActionKernel_eq_map]
  have h1 : Dist.tv
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (physicalPileNoise N p n hsum i a ha))
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileIdealNoise N p n hsum i))
      ≤ (physicalPileNoise N p n hsum i a ha).tv (pileIdealNoise N p n hsum i) :=
    Dist.tv_map_contraction _ _ _
  have hinj : Function.Injective (fun q => embedOneDeck N p n hsum i q) := by
    intro σ1 σ2 h
    exact embedOneDeck_injective_perm N p n hsum i σ1 σ2 h
  have h2 : (physicalPileNoise N p n hsum i a ha).tv (pileIdealNoise N p n hsum i) ≤
      ((n i).choose 2 : Rat) / a := by
    show Dist.tv ((localPull (n i) a ha).map (fun q => embedOneDeck N p n hsum i q))
        ((GSR.uniformDist (Equiv.Perm (Fin (n i)))).map (fun q => embedOneDeck N p n hsum i q)) ≤ _
    rw [Dist.tv_map_eq_injective _ _ _ hinj]
    exact localPull_tv (n i) a ha
  exact le_trans h1 h2

/-- **Physical telescope bound**: the actual physical protocol is within
`∑ i, choose(n_i, 2)/a_i` of the ideal p-pile protocol for every start law. -/
theorem physicalPileProtocol_tv_le_telescopeBound (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat) (ha : ∀ i, 0 < a i) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (physicalPileProtocol N p n hsum a ha))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBound p n a :=
  pileTelescope_list (List.finRange p)
    (fun i => physicalPileKernel N p n hsum i (a i) (ha i))
    (fun i => pileIdealKernel N p n hsum i)
    (fun i => ((n i).choose 2 : Rat) / a i)
    (fun i d => physicalPileKernel_tv_le N p n hsum i (a i) (ha i) d)
    μ

/-- **`t_i`-riffle form**: with `a_i = 2 ^ t_i`, the physical protocol is within
`∑ i, choose(n_i, 2)/2^{t_i}` of the ideal protocol. -/
theorem physicalPileProtocol_tv_le_telescopeBound_powerTwo (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ
        (physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity)))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBound p n (fun i => 2 ^ t i) :=
  physicalPileProtocol_tv_le_telescopeBound N p n hsum (fun i => 2 ^ t i)
    (fun i => by positivity) μ

/-- **Terminal (uniform-start) bound**: for the uniform start, the actual physical
protocol is within the telescope bound of the uniform deck. -/
theorem physicalPileProtocol_tv_uniform_le_telescopeBound (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat) (ha : ∀ i, 0 < a i) :
    Dist.tv (FiniteKernel.apply (GSR.uniformDist (Deck N))
        (physicalPileProtocol N p n hsum a ha))
      (GSR.uniformDist (Deck N))
      ≤ pileTelescopeBound p n a := by
  have h := physicalPileProtocol_tv_le_telescopeBound N p n hsum a ha (GSR.uniformDist (Deck N))
  rw [pileIdealProtocol_stationary N p n hsum] at h
  exact h

/-- **Actual binary-riffle costed list**: for each pile `i`, `t i` copies of the
physical per-pile `2`-label kernel, with declared nonnegative cost `c i`. -/
noncomputable def physicalRiffleList (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin p → Nat) (c : Fin p → Rat) (hc : ∀ i, 0 ≤ c i) :
    List (CostedKernel (Deck N)) :=
  (List.finRange p).flatMap (fun i => List.replicate (t i)
    ⟨physicalPileKernel N p n hsum i 2 (by decide), c i, hc i⟩)

/-- A replicate-sum identity over a flatMap: the sum of the flat-mapped
replicate list is the sum of the per-pile `(t i) * (c i)` terms. -/
theorem flatMap_replicate_sum (l : List (Fin p)) (t : Fin p → Nat) (c : Fin p → Rat) :
    ((l.flatMap fun i => List.replicate (t i) (c i)).sum) =
      (l.map fun i => (t i : Rat) * c i).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_append, ih, List.sum_replicate]
    simp

/-- The cost of the actual binary-riffle list. -/
theorem physicalRiffleList_cost (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin p → Nat) (c : Fin p → Rat) (hc : ∀ i, 0 ≤ c i) :
    CostedKernel.protocolCost (physicalRiffleList N p n hsum t c hc) =
      ((List.finRange p).map (fun i => (t i : Rat) * c i)).sum := by
  unfold physicalRiffleList CostedKernel.protocolCost
  rw [List.map_flatMap]
  simp only [List.map_replicate]
  rw [flatMap_replicate_sum (List.finRange p) t c]

/-- `compList` distributes over `++`. -/
private theorem compList_append' (xs ys : List (FiniteKernel (Deck N) (Deck N))) :
    compList (xs ++ ys) = FiniteKernel.comp (compList xs) (compList ys) := by
  induction xs with
  | nil => simp [compList]
  | cons K xs ih =>
    show compList (K :: xs ++ ys) = _
    rw [List.cons_append, compList_cons, ih, ← FiniteKernel.comp_assoc]
    rfl

/-- K first, then `m` copies of K is `compPow K (m+1)`. -/
private theorem comp_compPow (K : FiniteKernel (Deck N) (Deck N)) (m : Nat) :
    FiniteKernel.comp K (FiniteKernel.compPow K m) = FiniteKernel.compPow K (m + 1) := by
  induction m with
  | zero => simp [FiniteKernel.compPow_succ]
  | succ m ih =>
    show FiniteKernel.comp K (FiniteKernel.compPow K (m + 1)) = FiniteKernel.compPow K (m + 2)
    rw [FiniteKernel.compPow_succ]
    rw [← FiniteKernel.comp_assoc]
    rw [ih]
    rfl

/-- `compList` of a `replicate` is the `compPow` (K first, then `m` copies of K). -/
private theorem compList_replicate (K : FiniteKernel (Deck N) (Deck N)) (m : Nat) :
    compList (List.replicate m K) = FiniteKernel.compPow K m := by
  induction m with
  | zero => simp [compList]
  | succ m ih =>
    show compList (List.replicate (m + 1) K) = FiniteKernel.compPow K (m + 1)
    rw [List.replicate_succ, compList_cons, ih]
    exact comp_compPow K m

/-- `compList` of a flatMap of replicates is the pile-composition of the
per-pile `compPow`s. -/
private theorem compList_flatMap_replicate (l : List (Fin p)) (t : Fin p → Nat)
    (K : Fin p → FiniteKernel (Deck N) (Deck N)) :
    compList (l.flatMap fun i => List.replicate (t i) (K i)) =
      pileCompKernels (l.map fun i => FiniteKernel.compPow (K i) (t i)) := by
  induction l with
  | nil => simp [pileCompKernels, compList]
  | cons i l ih =>
    rw [List.flatMap_cons, List.map_cons]
    show compList (List.replicate (t i) (K i) ++ List.flatMap (fun i => List.replicate (t i) (K i)) l) =
      pileCompKernels ((K i).compPow (t i) :: List.map (fun i => (K i).compPow (t i)) l)
    unfold pileCompKernels
    show compList (List.replicate (t i) (K i) ++ List.flatMap (fun i => List.replicate (t i) (K i)) l) =
      FiniteKernel.comp (FiniteKernel.compPow (K i) (t i))
        (pileCompKernels (List.map (fun i => FiniteKernel.compPow (K i) (t i)) l))
    rw [compList_append', compList_replicate, ih]

/-- The execution of the actual binary-riffle list is the physical protocol with
the `2^{t i}`-label per-pile kernels. -/
theorem physicalRiffleList_execution (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (t : Fin p → Nat) (c : Fin p → Rat) (hc : ∀ i, 0 ≤ c i) :
    ProtocolCertificate.kernelOfCosted (physicalRiffleList N p n hsum t c hc) =
      physicalPileProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity) := by
  unfold physicalRiffleList ProtocolCertificate.kernelOfCosted
  rw [List.map_flatMap]
  simp only [List.map_replicate]
  rw [compList_flatMap_replicate]
  unfold physicalPileProtocol
  exact congrArg _ (List.map_congr_left fun i _ => physicalPileKernel_compPow N p n hsum i (t i))

end FiniteDeck
end Shufflemath
