module

public import Shufflemath.FiniteDeck.PileTelescope
public import Shufflemath.FiniteDeck.PhysicalProtocol
public import Shufflemath.FiniteDeck.FiberResetKernel
public import Shufflemath.GSR
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# G6 §2 — the sequential ideal protocol equals the fiber-reset kernel

`pileIdealProtocol N p n hsum = sourceIdealResetKernel (blockCap N p n)
(blockIsPartition N p n hsum)` — the sequential composition of the per-pile
ideal kernels (the telescope construction) is exactly the fiber-reset kernel
at the block partition.

## Route (guide §2.1–§2.2)

* `SupportFamily S` — a family of per-pile permutations that is the identity
  outside a finite support `S`.
* `familyDeck` — the glued deck over a family (mirrors `embedOneDeck`).
* `depUpdate` — the fresh-coordinate dependent update.
* `freshEquiv` — `SupportFamily S × G i ≃ SupportFamily (insert i S)`.

All proofs are fully Qed; standard axioms only.
-/

namespace Shufflemath
namespace FiniteDeck

open Shufflemath

/-! ### Structures -/

/-- A family of per-pile permutations that is the identity outside a finite
set `S` of piles. -/
structure SupportFamily (N : Nat) (p : Nat) (n : Fin p → Nat) (S : Finset (Fin p)) where
  f : ∀ j, Equiv.Perm (Fin (n j))
  outside : ∀ j, j ∉ S → f j = Equiv.refl _

/-- The transported per-pile permutation: conjugating `σ : Perm (Fin (n j))`
through the canonical enumeration of pile `j`'s block. -/
noncomputable def familyPerm (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (j : Fin p) (σ : Equiv.Perm (Fin (n j))) :
    Equiv.Perm ↥(blockCap N p n j) :=
  (Equiv.trans ((blockEnumeration N p n hsum j).symm) σ).trans (blockEnumeration N p n hsum j)

/-- The glued deck for a family of per-pile permutations. -/
noncomputable def glueFamily (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (u : ∀ j, Equiv.Perm (Fin (n j))) : Deck N :=
  glueBlocks (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => familyPerm N p n hsum j (u j))

/-- The deck produced by applying a family to `d`. -/
noncomputable def familyDeck (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (d : Deck N) : Deck N :=
  (glueFamily N p n hsum u).trans d

/-- SupportFamily extensionality: two families with the same underlying
function are equal (the outside proof is a Prop). -/
theorem SupportFamily_ext {N p : Nat} {n : Fin p → Nat} {S : Finset (Fin p)}
    (f f' : SupportFamily N p n S) (h : ∀ j, f.f j = f'.f j) : f = f' := by
  cases f with | mk fa ha =>
  cases f' with | mk fb hb =>
  congr
  funext j
  exact h j

/-! ### The fresh-coordinate dependent update -/

noncomputable def depUpdate (N p : Nat) (n : Fin p → Nat)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (i : Fin p) (q : Equiv.Perm (Fin (n i)))
    (j : Fin p) : Equiv.Perm (Fin (n j)) :=
  if h : j = i then (h.symm ▸ q) else u j

theorem depUpdate_self (N p : Nat) (n : Fin p → Nat)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (i : Fin p) (q : Equiv.Perm (Fin (n i))) :
    depUpdate N p n u i q i = q := by
  simp [depUpdate]

theorem depUpdate_other (N p : Nat) (n : Fin p → Nat)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (i : Fin p) (q : Equiv.Perm (Fin (n i)))
    (j : Fin p) (h : j ≠ i) :
    depUpdate N p n u i q j = u j := by
  have hnot : ¬j = i := fun h' => h h'
  simp [depUpdate, hnot]

/-! ### Pointwise evaluation -/

/-- Evaluation of the glued action of a family at a block position. -/
theorem familyDeck_blockPos (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (d : Deck N) (i : Fin p) (y : Fin (n i)) :
    familyDeck N p n hsum u d (blockPos N p n hsum i y) =
      d (blockPos N p n hsum i (u i y)) := by
  classical
  unfold familyDeck glueFamily
  rw [Equiv.trans_apply]
  have hx : blockPos N p n hsum i y ∈ blockCap N p n i := by
    rw [memBlockCap_iff]
    show prefixCap p n i ≤ prefixCap p n i + y.val ∧ prefixCap p n i + y.val < prefixCap p n i + n i
    exact ⟨by omega, by omega⟩
  have hgl := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => familyPerm N p n hsum j (u j)) i (blockPos N p n hsum i y) hx
  rw [hgl]
  have hA : blockEnumeration N p n hsum i y = ⟨blockPos N p n hsum i y, hx⟩ := rfl
  have hsymm : (blockEnumeration N p n hsum i).symm ⟨blockPos N p n hsum i y, hx⟩ = y := by
    rw [← hA]
    exact Equiv.symm_apply_apply (blockEnumeration N p n hsum i) y
  simp only [familyPerm, Equiv.trans_apply]
  rw [hsymm]
  rfl

/-- General evaluation: applying `familyDeck` to `d` at any block-block position. -/
theorem familyDeck_pos_eq (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (u : ∀ j, Equiv.Perm (Fin (n j))) (d : Deck N) (j : Fin p) (x : Fin N)
    (hx : x ∈ blockCap N p n j) :
    familyDeck N p n hsum u d x =
      d (blockPos N p n hsum j ((u j) ((blockEnumeration N p n hsum j).symm ⟨x, hx⟩))) := by
  classical
  unfold familyDeck glueFamily
  rw [Equiv.trans_apply]
  have hgl := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => familyPerm N p n hsum j (u j)) j x hx
  rw [hgl]
  simp only [familyPerm, Equiv.trans_apply]
  rfl

/-! ### The fresh-coordinate equiv -/

/-- Forward map: update pile `i` to `q`; outside piles unchanged. -/
noncomputable def freshToFun (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p))
    (i : Fin p) (hfresh : i ∉ S) (P : SupportFamily N p n S × Equiv.Perm (Fin (n i))) :
    SupportFamily N p n (insert i S) where
  f := depUpdate N p n P.1.f i P.2
  outside := by
    intro j hj
    rw [Finset.mem_insert] at hj
    push_neg at hj
    exact depUpdate_other N p n P.1.f i P.2 j hj.1 |>.trans (P.1.outside j hj.2)

/-- Backward map: drop pile `i`'s value (it is necessarily `refl`); the
insert pile is `i = refl` on the fresh subtype. -/
noncomputable def freshFromFun (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p))
    (i : Fin p) (hfresh : i ∉ S) (g : SupportFamily N p n (insert i S)) :
    SupportFamily N p n S × Equiv.Perm (Fin (n i)) :=
  ( { f := fun j => if h : j = i then (h.symm ▸ Equiv.refl _) else g.f j
      outside := by
        intro j hj
        by_cases hji : j = i
        · rw [hji]
          simp
        · -- j ≠ i: the else branch is g.f j, which is refl for j ∉ insert i S
          have hj_in : j ∉ insert i S := by
            rw [Finset.mem_insert]
            exact not_or.mpr ⟨hji, hj⟩
          simp [hji]
          exact g.outside j hj_in },
    g.f i )

/-- Round trip 1: `freshFromFresh (freshToFun P) = P`. -/
theorem fresh_left_inv (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p))
    (i : Fin p) (hfresh : i ∉ S)
    (P : SupportFamily N p n S × Equiv.Perm (Fin (n i))) :
    freshFromFun N p n S i hfresh (freshToFun N p n S i hfresh P) = P := by
  apply Prod.ext
  · apply SupportFamily_ext _ _
    intro j
    by_cases hji : j = i
    · rw [hji]
      show (if h : i = i then (h.symm ▸ Equiv.refl _) else (freshToFun N p n S i hfresh P).f i) = P.1.f i
      have hfreshP : P.1.f i = Equiv.refl _ := P.1.outside i hfresh
      rw [hfreshP]
      simp
    · show (if h : j = i then (h.symm ▸ Equiv.refl _) else (freshToFun N p n S i hfresh P).f j) = P.1.f j
      simp [hji]
      show depUpdate N p n P.1.f i P.2 j = P.1.f j
      exact depUpdate_other N p n P.1.f i P.2 j hji
  · show (freshFromFun N p n S i hfresh (freshToFun N p n S i hfresh P)).2 = P.2
    show (freshToFun N p n S i hfresh P).f i = P.2
    show depUpdate N p n P.1.f i P.2 i = P.2
    exact depUpdate_self N p n P.1.f i P.2

/-- Round trip 2: `freshToFresh (freshFromFun g) = g`. -/
theorem fresh_right_inv (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p))
    (i : Fin p) (hfresh : i ∉ S)
    (g : SupportFamily N p n (insert i S)) :
    freshToFun N p n S i hfresh (freshFromFun N p n S i hfresh g) = g := by
  have hfirst : ∀ j, (freshToFun N p n S i hfresh (freshFromFun N p n S i hfresh g)).f j = g.f j := by
    intro j
    by_cases hji : j = i
    · rw [hji]
      show depUpdate N p n (freshFromFun N p n S i hfresh g).1.f i (g.f i) i = g.f i
      rw [depUpdate_self]
    · show depUpdate N p n (freshFromFun N p n S i hfresh g).1.f i (g.f i) j = g.f j
      rw [depUpdate_other N p n (freshFromFun N p n S i hfresh g).1.f i (g.f i) j hji]
      show (freshFromFun N p n S i hfresh g).1.f j = g.f j
      show (fun k => if h : k = i then (h.symm ▸ Equiv.refl _) else g.f k) j = g.f j
      simp [hji]
  cases g with | mk gg gout =>
  exact SupportFamily_ext _ _ hfirst

/-- The fresh-coordinate equiv: `SupportFamily S × G i ≃ SupportFamily (insert i S)`. -/
noncomputable def freshEquiv (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p))
    (i : Fin p) (hfresh : i ∉ S) :
    (SupportFamily N p n S × Equiv.Perm (Fin (n i))) ≃ SupportFamily N p n (insert i S) where
  toFun P := freshToFun N p n S i hfresh P
  invFun g := freshFromFun N p n S i hfresh g
  left_inv P := fresh_left_inv N p n S i hfresh P
  right_inv g := fresh_right_inv N p n S i hfresh g

/-- Local copy of `embedOneDeck_not_block` (same proof; avoids the heavier import). -/
theorem embedOneDeck_not_block_aux (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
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

/-! ### The fresh-coordinate sample identity -/

/-- **Sample identity**: applying the single-pile embedding of `q` to the
family-deck of `u` (with `u i = refl`) equals the family-deck of the updated
family.  This is the sampling step of the sequential-reset identification. -/
theorem familyDeck_update_eq_embedOneDeck_trans (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (u : ∀ j, Equiv.Perm (Fin (n j)))
    (i : Fin p) (q : Equiv.Perm (Fin (n i))) (d : Deck N)
    (hfresh : u i = Equiv.refl _) :
    familyDeck N p n hsum (depUpdate N p n u i q) d =
      (embedOneDeck N p n hsum i q).trans (familyDeck N p n hsum u d) := by
  ext x
  by_cases hx : x ∈ blockCap N p n i
  · -- in the fresh block
    have hupd : (depUpdate N p n u i q) i = q := depUpdate_self N p n u i q
    have hL := familyDeck_pos_eq N p n hsum (depUpdate N p n u i q) d i x hx
    rw [hupd] at hL
    have heb := embedOneDeck_eval N p n hsum i q x i hx rfl
    rw [Equiv.trans_apply, heb]
    have hR := familyDeck_pos_eq N p n hsum u d i
      ((blockEnumeration N p n hsum i (q ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))).val)
      (blockEnumeration N p n hsum i (q ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))).property
    rw [hL, hR]
    have hsymm2 : (blockEnumeration N p n hsum i).symm
        ⟨(blockEnumeration N p n hsum i (q ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))).val,
         (blockEnumeration N p n hsum i (q ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩))).property⟩ =
      q ((blockEnumeration N p n hsum i).symm ⟨x, hx⟩) :=
      Equiv.symm_apply_apply (blockEnumeration N p n hsum i) _
    rw [hfresh, hsymm2]
    rfl
  · -- outside the fresh block
    obtain ⟨j, hjx⟩ := (blockIsPartition N p n hsum).1 x
    have hj_ne : j ≠ i := by
      intro hjj
      rw [hjj] at hjx
      exact hx hjx
    have hupd : (depUpdate N p n u i q) j = u j := depUpdate_other N p n u i q j hj_ne
    have hL := familyDeck_pos_eq N p n hsum (depUpdate N p n u i q) d j x hjx
    rw [hupd] at hL
    have heb := embedOneDeck_not_block_aux N p n hsum i q x j hj_ne hjx
    rw [Equiv.trans_apply, heb, hL]
    rw [familyDeck_pos_eq N p n hsum u d j x hjx]

end FiniteDeck
end Shufflemath

namespace Shufflemath.FiniteDeck

open Shufflemath.FiniteDeck

/-- The identity kernel applied to a point mass is the point mass. -/
theorem apply_pointMass_identity (N : Nat) (d : Deck N) :
    FiniteKernel.apply (Dist.pointMass d) FiniteKernel.identity = Dist.pointMass d := by
  simp [FiniteKernel.apply_pointMass, FiniteKernel.identity]
  rfl

/-- `pileCompKernels` with a snoc on the right factors as the composition of the
prefix's protocol with the final kernel. -/
theorem pileCompKernels_snoc_append (N p : Nat) (n : Fin p → Nat)
    (ys : List (FiniteKernel (Deck N) (Deck N)))
    (K : FiniteKernel (Deck N) (Deck N)) :
    pileCompKernels (ys ++ [K]) = FiniteKernel.comp (pileCompKernels ys) K := by
  induction ys with
  | nil =>
    simp [pileCompKernels, FiniteKernel.comp_id_right, FiniteKernel.comp_id_left]
  | cons y ys ih =>
    show pileCompKernels ((y :: ys) ++ [K]) = _
    rw [List.cons_append]
    show (FiniteKernel.comp y (pileCompKernels (ys ++ [K]))) = _
    rw [ih]
    exact (FiniteKernel.comp_assoc (y : FiniteKernel (Deck N) (Deck N)) _ _).symm

end Shufflemath.FiniteDeck

namespace Shufflemath.FiniteDeck

/-- The support family is finite: a subtype of the (finite) Pi of per-pile permutations. -/
instance : Fintype (SupportFamily N p n S) := by
  classical
  haveI : Fintype (∀ j, Equiv.Perm (Fin (n j))) := by infer_instance
  haveI : Fintype {f : ∀ j, Equiv.Perm (Fin (n j)) // ∀ j, j ∉ S → f j = Equiv.refl _} :=
    Fintype.subtype (Finset.univ.filter (fun g => ∀ j, j ∉ S → g j = Equiv.refl _)) (fun _ => by simp [Finset.mem_filter])
  exact Fintype.ofEquiv _
    (⟨fun y => ⟨y.1, y.2⟩,
      fun g => ⟨g.f, g.outside⟩,
      fun y => Subtype.ext rfl,
      fun g => rfl⟩ :
      {f : ∀ j, Equiv.Perm (Fin (n j)) // ∀ j, j ∉ S → f j = Equiv.refl _} ≃ SupportFamily N p n S)

noncomputable def supportFamilyExists (N p : Nat) (n : Fin p → Nat) (S : Finset (Fin p)) :
    SupportFamily N p n S :=
  ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

instance : Nonempty (SupportFamily N p n S) := ⟨supportFamilyExists N p n S⟩

/-- **Step lemma**: applying the `i`-th ideal kernel to the support-family
uniform law gives the uniform law on the bigger support (fresh pile `i`). -/
theorem apply_pileIdealKernel_on_support_map (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (d : Deck N) (S : Finset (Fin p)) (i : Fin p)
    (hfresh : i ∉ S) :
    FiniteKernel.apply ((GSR.uniformDist (SupportFamily N p n S)).map
        (fun g => familyDeck N p n hsum g.f d))
      (pileIdealKernel N p n hsum i) =
    (GSR.uniformDist (SupportFamily N p n (insert i S))).map
      (fun g => familyDeck N p n hsum g.f d) := by
  classical
  letI : Nonempty (SupportFamily N p n S) := ⟨⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩⟩
  letI : Nonempty (SupportFamily N p n (insert i S)) := ⟨⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩⟩
  letI : Nonempty (Equiv.Perm (Fin (n i))) := ⟨Equiv.refl _⟩
  -- Step 1: rewrite the kernel application into the product-shaped apply
  have stepBC : ∀ g : SupportFamily N p n S, pileIdealKernel N p n hsum i (familyDeck N p n hsum g.f d)
      = (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map
        (fun q => familyDeck N p n hsum (depUpdate N p n g.f i q) d) := by
    intro g
    unfold pileIdealKernel pileIdealNoise permutationActionKernel
    rw [Convexity.StdSimplex.map_map]
    have hf : (fun q => Equiv.trans (embedOneDeck N p n hsum i q) (familyDeck N p n hsum g.f d)) =
        (fun q => familyDeck N p n hsum (depUpdate N p n g.f i q) d) := by
      funext q
      exact (familyDeck_update_eq_embedOneDeck_trans N p n hsum g.f i q d
        (g.outside i hfresh)).symm
    rw [hf]
  have stepA : ((GSR.uniformDist (SupportFamily N p n S)).map
        (fun g => familyDeck N p n hsum g.f d)).map
        (fun d' => pileIdealKernel N p n hsum i d')
        = (GSR.uniformDist (SupportFamily N p n S)).map
          (fun g => pileIdealKernel N p n hsum i (familyDeck N p n hsum g.f d)) := by
    rw [Convexity.StdSimplex.map_map]
  have step : FiniteKernel.apply ((GSR.uniformDist (SupportFamily N p n S)).map
        (fun g => familyDeck N p n hsum g.f d))
      (pileIdealKernel N p n hsum i)
    =
    FiniteKernel.apply (GSR.uniformDist (SupportFamily N p n S))
      (fun g => (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map
        (fun q => familyDeck N p n hsum (depUpdate N p n g.f i q) d)) := by
    unfold FiniteKernel.apply
    rw [stepA]
    have stepD : ((GSR.uniformDist (SupportFamily N p n S)).map
        (fun g => pileIdealKernel N p n hsum i (familyDeck N p n hsum g.f d))).join
        = ((GSR.uniformDist (SupportFamily N p n S)).map
          (fun g => (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map
            (fun q => familyDeck N p n hsum (depUpdate N p n g.f i q) d))).join := by
      have hf2 : (fun (g : SupportFamily N p n S) =>
          pileIdealKernel N p n hsum i (familyDeck N p n hsum g.f d))
          = (fun (g : SupportFamily N p n S) => (GSR.uniformDist (Equiv.Perm (Fin (n i)))).map
            (fun q => familyDeck N p n hsum (depUpdate N p n g.f i q) d)) := by
        funext (g : SupportFamily N p n S)
        exact stepBC g
      rw [hf2]
    rw [stepD]
  rw [step]
  -- Step 2: two-uniform source theorem
  rw [GSR.apply_uniform_uniform_eq_product]
  -- Step 3: factor through the fresh-coordinate equiv
  have hfun : (fun q : SupportFamily N p n S × Equiv.Perm (Fin (n i)) =>
      familyDeck N p n hsum (depUpdate N p n q.1.f i q.2) d) =
    (fun q => familyDeck N p n hsum ((freshEquiv N p n S i hfresh).toFun q).f d) := by
    funext q
    rfl
  rw [hfun]
  have hkey2 : (GSR.uniformDist (SupportFamily N p n S × Equiv.Perm (Fin (n i)))).map
      (fun q => familyDeck N p n hsum ((freshEquiv N p n S i hfresh).toFun q).f d)
      = ((GSR.uniformDist (SupportFamily N p n S × Equiv.Perm (Fin (n i)))).map
        (freshEquiv N p n S i hfresh)).map
        (fun g => familyDeck N p n hsum g.f d) := by
    rw [Convexity.StdSimplex.map_map]
    rfl
  rw [hkey2]
  rw [GSR.map_bijective_uniformDist]

end Shufflemath.FiniteDeck

namespace Shufflemath.FiniteDeck

/-! ### The point-mass induction and the final kernel equality -/

/-- The identity-family deck equals the identity deck. -/
theorem familyDeck_refl_fam (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (f : ∀ j, Equiv.Perm (Fin (n j))) (hrefl : ∀ j, f j = Equiv.refl _) (d : Deck N) :
    familyDeck N p n hsum f d = d := by
  ext x
  obtain ⟨j, hx⟩ := (blockIsPartition N p n hsum).1 x
  unfold familyDeck glueFamily
  rw [Equiv.trans_apply]
  have hgl := glueBlocks_apply_member (blockCap N p n) (blockCap N p n)
    (blockIsPartition N p n hsum) (blockIsPartition N p n hsum)
    (fun j => familyPerm N p n hsum j (f j)) j x hx
  rw [hgl]
  simp only [familyPerm, Equiv.trans_apply]
  rw [hrefl j]
  simp [Equiv.trans_apply, Equiv.refl_apply]

variable {N : Nat} {p : Nat}
/-- **The support-family induction invariant.** After applying each `i` in a nodup
list `xs` once, the point-mass row is the uniform law on `SupportFamily` of the
processed set, pushed through `familyDeck`. -/
theorem pileCompKernels_apply_pointMass (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (xs : List (Fin p)) :
    (hnodup : xs.Nodup) → (d : Deck N) →
    FiniteKernel.apply (Dist.pointMass d)
        (pileCompKernels (xs.map fun i => pileIdealKernel N p n hsum i)) =
      (GSR.uniformDist (SupportFamily N p n xs.toFinset)).map
        (fun f => familyDeck N p n hsum f.f d) := by
  induction xs using List.reverseRecOn generalizing n hsum with
  | nil =>
    intro hnodup d
    have hL : FiniteKernel.apply (Dist.pointMass d)
        (pileCompKernels ([].map fun i => pileIdealKernel N p n hsum i)) = Dist.pointMass d := by
      simp [pileCompKernels]
    have hnot : ∀ j, j ∉ ([] : List (Fin p)).toFinset := by
      intro j
      simp
    have hsub : ∀ f : SupportFamily N p n ([] : List (Fin p)).toFinset,
        f = supportFamilyExists N p n ([] : List (Fin p)).toFinset := fun f =>
      SupportFamily_ext _ _ (fun j => f.outside j (hnot j))
    haveI : Subsingleton (SupportFamily N p n ([] : List (Fin p)).toFinset) :=
      ⟨fun f g => (hsub f).trans (hsub g).symm⟩
    rw [hL]
    rw [uniformDist_subsingleton_eq (supportFamilyExists N p n ([] : List (Fin p)).toFinset)]
    simp only [Dist.pointMass, Convexity.StdSimplex.map_single]
    have hrefl : ∀ j, (supportFamilyExists N p n ([] : List (Fin p)).toFinset).f j = Equiv.refl _ :=
      fun _ => rfl
    rw [familyDeck_refl_fam N p n hsum
        (supportFamilyExists N p n ([] : List (Fin p)).toFinset).f hrefl d]
  | append_singleton ys x ih =>
    intro hnodup d
    have hnodup_ys : ys.Nodup := hnodup.of_append_left
    have hyx_mem : x ∉ ys := List.disjoint_singleton.1 (List.nodup_append'.1 hnodup).2.2
    have hyx_mem_fs : x ∉ ys.toFinset := fun hmem => hyx_mem (List.mem_toFinset.1 hmem)
    simp only [List.map_append, List.map_singleton]
    rw [pileCompKernels_snoc_append N p n _ _]
    rw [← FiniteKernel.apply_comp]
    have hIH : FiniteKernel.apply (Dist.pointMass d) (pileCompKernels (List.map (fun i => pileIdealKernel N p n hsum i) ys)) =
        Convexity.StdSimplex.map (fun f => familyDeck N p n hsum f.f d)
          (GSR.uniformDist (SupportFamily N p n ys.toFinset)) := ih n hsum hnodup_ys d
    rw [hIH]
    rw [apply_pileIdealKernel_on_support_map N p n hsum d ys.toFinset x hyx_mem_fs]
    have htop : (ys ++ [x]).toFinset = insert x ys.toFinset := by
      ext z
      simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, List.mem_toFinset]
      tauto
    rw [htop]

/-- The conjugation equiv: univ-support families to the local per-pile per-pile permutations. -/
noncomputable def supportUnivEquiv (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) :
    SupportFamily N p n (Finset.univ : Finset (Fin p)) ≃ (∀ i : Fin p, Equiv.Perm ↥(blockCap N p n i)) where
  toFun f := fun i => (blockEnumeration N p n hsum i).permCongr (f.f i)
  invFun u := ⟨fun i => (blockEnumeration N p n hsum i).permCongr.symm (u i),
    fun i hi => absurd (Finset.mem_univ i) hi⟩
  left_inv f := by
    apply SupportFamily_ext
    intro i
    show (blockEnumeration N p n hsum i).permCongr.symm ((blockEnumeration N p n hsum i).permCongr (f.f i)) = f.f i
    exact Equiv.symm_apply_apply _ _
  right_inv u := by
    funext i
    exact Equiv.apply_symm_apply _ _

/-- The glued deck of the conjugated family equals the glued deck of the original. -/
theorem familyDeck_supportUnivEquiv_symm (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (u : ∀ i : Fin p, Equiv.Perm ↥(blockCap N p n i)) (d : Deck N) :
    familyDeck N p n hsum ((supportUnivEquiv N p n hsum).symm u).f d =
      (glueBlocks (blockCap N p n) (blockCap N p n) (blockIsPartition N p n hsum)
        (blockIsPartition N p n hsum) u).trans d := by
  unfold familyDeck glueFamily
  have hfamily : (fun j => familyPerm N p n hsum j (((supportUnivEquiv N p n hsum).symm u).f j))
      = (fun j => u j : ∀ j, Equiv.Perm ↥(blockCap N p n j)) := by
    funext i
    show (blockEnumeration N p n hsum i).permCongr
        ((blockEnumeration N p n hsum i).permCongr.symm (u i)) = u i
    exact Equiv.apply_symm_apply _ _
  rw [hfamily]

/-- **G6/§3.2 — the sequential ideal protocol equals the fiber-reset kernel.**
Both kernels are the uniform local-permutation action on the deck: the sequential
chain of per-pile ideal kernels (`pileIdealProtocol`) and the ideal source-reset
kernel (`sourceIdealResetKernel`). -/
theorem pileIdealProtocol_eq_reset (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) :
    pileIdealProtocol N p n hsum =
      sourceIdealResetKernel (blockCap N p n) (blockIsPartition N p n hsum) := by
  funext d
  calc (pileIdealProtocol N p n hsum) d
      = FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum) :=
        (FiniteKernel.apply_pointMass d _).symm
    _ = (GSR.uniformDist (SupportFamily N p n (Finset.univ : Finset (Fin p)))).map
        (fun f => familyDeck N p n hsum f.f d) := by
      unfold pileIdealProtocol
      rw [pileCompKernels_apply_pointMass n hsum (List.finRange p) (List.nodup_finRange p) d]
      rw [List.toFinset_finRange]
    _ = (GSR.uniformDist (∀ i : Fin p, Equiv.Perm ↥(blockCap N p n i))).map
        (fun u => (glueBlocks (blockCap N p n) (blockCap N p n) (blockIsPartition N p n hsum)
          (blockIsPartition N p n hsum) u).trans d) := by
      rw [← GSR.map_bijective_uniformDist (supportUnivEquiv N p n hsum).symm]
      rw [Convexity.StdSimplex.map_map]
      rw [show (fun u => familyDeck N p n hsum ((supportUnivEquiv N p n hsum).symm u).f d)
          = (fun u => (glueBlocks (blockCap N p n) (blockCap N p n) (blockIsPartition N p n hsum)
            (blockIsPartition N p n hsum) u).trans d) from
          funext fun u => familyDeck_supportUnivEquiv_symm N p n hsum u d]
    _ = (sourceIdealResetKernel (blockCap N p n) (blockIsPartition N p n hsum)) d := by
      rw [sourceIdealResetKernel_eq_localPermutationActionKernel]
      unfold permutationActionKernel
      rw [Convexity.StdSimplex.map_map]
  -- kernels equal as functions

end Shufflemath.FiniteDeck
