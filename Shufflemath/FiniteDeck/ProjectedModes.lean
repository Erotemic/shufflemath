module

public import Shufflemath.FiniteDeck.SignedPairEigenfunction
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Projected modes of the Bernoulli--Laplace exchange (strategy guide §2.1)

The microscopic signed modes `F_j` live on the `m`-member piles
`Membership N m`.  Pushing them through the uniform count-fiber lift
`uniformCountFiberMembership p` turns them into functions `f_j` on the
macrostate space `BLState N m r`.  The G4 macro-intertwining
(`g4MacroIntertwining`) together with the microscopic eigenfunction identity
(`applyFn_signedMode_eq_blEigenvalue_mul`) then shows each `f_j` is an
eigenfunction of the macro Bernoulli--Laplace exchange kernel
`blExchangeKernel p` with the Johnson eigenvalue `blEigenvalue N m k j`:

```
applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN)
  = fun x => blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x .
```

This is the first step of the guide's §2 spectral-projection program: the
macro chain diagonalises on the projected signed-pair modes, which is what
feeds the TV-contraction estimates (guide §2.2--§2.3) built on top of this
module.
-/

/-- **Projected mode** (guide §2.1): the microscopic signed mode `F_j` pushed
through the uniform count-fiber lift, as a function on the admissible
macrostates: `f_j = applyFn (uniformCountFiberMembership p) F_j`. -/
noncomputable def blProjectedMode (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    BLState p.N p.m p.r → Rat :=
  applyFn (uniformCountFiberMembership p)
    (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)

/-- **Macro eigenfunction identity** (guide §2.1): each projected mode is an
eigenfunction of the macro Bernoulli--Laplace exchange kernel with the Johnson
eigenvalue.  The chain is:
`applyFn Q (applyFn U F_j) = applyFn (Q ⊳ U) F_j` (`applyFn_comp`),
`Q ⊳ U = U ⊳ P` (`g4MacroIntertwining`),
`applyFn (U ⊳ P) F_j = applyFn U (applyFn P F_j)` (`applyFn_comp`),
`applyFn P F_j = λ_j · F_j` (microscopic identity), and scalar extraction
(`applyFn_smul`). -/
theorem blProjectedMode_eigen (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) =
      fun x => blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x := by
  funext x
  simp only [blProjectedMode]
  rw [← applyFn_comp (blExchangeKernel p) (uniformCountFiberMembership p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)]
  rw [← g4MacroIntertwining p]
  rw [applyFn_comp (uniformCountFiberMembership p) (subsetExchangeMembershipKernel p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)]
  have heig : applyFn (subsetExchangeMembershipKernel p)
      (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1) =
      fun S => blEigenvalue p.N p.m p.k j *
        signedMode p.N p.r j p.hrN hj hjN S.1 := by
    funext S
    exact applyFn_signedMode_eq_blEigenvalue_mul p j hj hjN S
  rw [heig]
  have hsmul : (fun S => blEigenvalue p.N p.m p.k j *
        signedMode p.N p.r j p.hrN hj hjN S.1) =
      blEigenvalue p.N p.m p.k j •
        (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1) := by
    funext S
    rfl
  rw [hsmul, applyFn_smul]
  rfl

/-- Pointwise form of `blProjectedMode_eigen`. -/
theorem blProjectedMode_eigen_apply (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (x : BLState p.N p.m p.r) :
    applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) x =
      blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x :=
  congrFun (blProjectedMode_eigen p j hj hjN) x

/-- The `j = 0` projected mode is the constant function `1` (the empty signed
mode, averaged over the uniform fibre), matching `blEigenvalue_zero`. -/
theorem blProjectedMode_zero (p : ExchangeAdmissible) :
    blProjectedMode p 0 (Nat.zero_le p.r) (by simpa using p.hrN) = fun _ => 1 := by
  funext x
  simp only [blProjectedMode, applyFn]
  simp only [signedMode_zero]
  have h2 : (∑ S : Membership p.N p.m,
      Dist.mass (uniformCountFiberMembership p x) S * 1) =
      ∑ S : Membership p.N p.m, Dist.mass (uniformCountFiberMembership p x) S := by
    apply Finset.sum_congr rfl
    intro S _
    ring
  rw [h2]
  exact Dist.sum_mass _

/-! ### Cardinality of the macrostate interval -/

/-- **Cardinality of the macrostate space** (guide §4): the admissible
special-card counts form the integer interval `blLo .. blHi`, whose length
is the projected degree `min (min m (N - m)) (min r (N - r))`.  This
identifies the dimension of the function space
`BLState N m r → Rat` with the number `d + 1` of projected modes, the
prerequisite for the eigenbasis theorem (`blProjectedMode_basis`). -/
theorem blState_card (N m r : Nat) (hm : m ≤ N) (hr : r ≤ N) :
    Fintype.card (BLState N m r) = min (min m (N - m)) (min r (N - r)) + 1 := by
  have hcard : Fintype.card (BLState N m r) =
      (Finset.Icc (blLo N m r) (blHi N m r)).card :=
    Fintype.card_ofFinset (Finset.Icc (blLo N m r) (blHi N m r))
      (fun x => by simp only [Finset.mem_Icc, Set.mem_Icc])
  rw [hcard, Nat.card_Icc, blHi_def, blLo_def]
  omega

/-- Admissible form of `blState_card`. -/
theorem blState_card_adm (p : ExchangeAdmissible) :
    Fintype.card (BLState p.N p.m p.r) =
      min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1 :=
  blState_card p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN

/-! ### Orthogonality of projected modes under detailed balance (guide §2.2) -/

/-- **Orthogonality identity**: the projected modes are eigenfunctions of the
exchange kernel (`blProjectedMode_eigen`), and the kernel is self-adjoint in
the stationary-weighted bilinear form (`selfAdjoint_of_detailedBalance` +
`blDetailedBalance`).  Comparing the two evaluations of
`weightedInner π f_i (P f_j)` gives `(λ_i - λ_j) · ⟨f_i, f_j⟩_π = 0`. -/
theorem weightedInner_blProjectedMode_sub_mul (p : ExchangeAdmissible) (i j : Nat)
    (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    (blEigenvalue p.N p.m p.k i - blEigenvalue p.N p.m p.k j) *
      weightedInner (blStationaryDist p)
        (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 := by
  have hadj :
      weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
          (applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN)) =
        weightedInner (blStationaryDist p) (blProjectedMode p j hj hjN)
          (applyFn (blExchangeKernel p) (blProjectedMode p i hi hiN)) :=
    selfAdjoint_of_detailedBalance (blStationaryDist p) (blExchangeKernel p)
      (blDetailedBalance p) (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN)
  have heig_j :
      applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) =
        blEigenvalue p.N p.m p.k j • blProjectedMode p j hj hjN := by
    funext x
    rw [blProjectedMode_eigen_apply p j hj hjN x]
    simp [Pi.smul_apply, smul_eq_mul]
  have heig_i :
      applyFn (blExchangeKernel p) (blProjectedMode p i hi hiN) =
        blEigenvalue p.N p.m p.k i • blProjectedMode p i hi hiN := by
    funext x
    rw [blProjectedMode_eigen_apply p i hi hiN x]
    simp [Pi.smul_apply, smul_eq_mul]
  rw [heig_j, weightedInner_smul_right, heig_i, weightedInner_smul_right] at hadj
  have hsymm :
      weightedInner (blStationaryDist p) (blProjectedMode p j hj hjN)
          (blProjectedMode p i hi hiN) =
        weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
          (blProjectedMode p j hj hjN) :=
    weightedInner_comm (blStationaryDist p) (blProjectedMode p j hj hjN)
      (blProjectedMode p i hi hiN)
  rw [hsymm] at hadj
  have key :
      (blEigenvalue p.N p.m p.k i - blEigenvalue p.N p.m p.k j) *
          weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
            (blProjectedMode p j hj hjN) =
        blEigenvalue p.N p.m p.k i *
            weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
              (blProjectedMode p j hj hjN)
          - blEigenvalue p.N p.m p.k j *
            weightedInner (blStationaryDist p) (blProjectedMode p i hi hiN)
              (blProjectedMode p j hj hjN) := by ring
  rw [key, hadj]
  ring

/-- **Distinct eigenvalues force orthogonal modes**: the degenerate case of
`weightedInner_blProjectedMode_sub_mul` when `λ_i ≠ λ_j`. -/
theorem weightedInner_blProjectedMode_eq_zero_of_ne (p : ExchangeAdmissible)
    (i j : Nat) (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hne : blEigenvalue p.N p.m p.k i ≠ blEigenvalue p.N p.m p.k j) :
    weightedInner (blStationaryDist p)
      (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 :=
  (mul_eq_zero.mp (weightedInner_blProjectedMode_sub_mul p i j hi hiN hj hjN)).resolve_left
    (sub_ne_zero.mpr hne)

/-! ### Nonvanishing of the projected modes (guide §2.2)

The guide's argument: at the upper endpoint `hi = blHi N m r = min m r`
every signed-mode factor on the count fiber is `0` or `+1` (when
`r ≤ m`, all marked cards are present, so the A-factor is `1` and the
B-factor is `0` or `1`; when `m ≤ r`, every pile card is marked, so the
B-factor is `0` and the A-factor is `0` or `1`), and there is one fiber
member where every factor is `+1` (the guide's explicit witness).  The
fiber average is then `≥ 1 / #fiber > 0`, and strict positivity of the
stationary mass (`blStationary_pos`) turns this into positivity of the
π-weighted norm-square — the eigenbasis input. -/

section Nonvanishing

/-- Membership in the marked set: the cards with index `< r`. -/
theorem mem_markedSet_iff (N r : Nat) {hr : r ≤ N} (i : Fin N) :
    i ∈ markedSet N r hr ↔ i.val < r := by
  constructor
  · intro h
    obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
    have hv : a.val = i.val := congrArg Fin.val hEq
    rw [← hv]
    exact a.isLt
  · intro h
    refine Finset.mem_image.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [Fin.val_castLE]

/-- Membership in the first `m` deck positions. -/
theorem mem_leftPositions_iff (N m : Nat) {hm : m ≤ N} (i : Fin N) :
    i ∈ leftPositions N m hm ↔ i.val < m := by
  constructor
  · intro h
    obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp h
    have hv : a.val = i.val := congrArg Fin.val hEq
    rw [← hv]
    exact a.isLt
  · intro h
    refine Finset.mem_image.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    simp only [Fin.val_castLE]

/-- The offset deck block `a, a+1, ..., a+b-1` as a finset of positions. -/
def posBlock (N a b : Nat) (hab : a + b ≤ N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin b)).image
    (fun i : Fin b => ⟨a + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt a) hab⟩)

theorem posBlock_card (N a b : Nat) (hab : a + b ≤ N) : (posBlock N a b hab).card = b := by
  unfold posBlock
  rw [Finset.card_image_of_injective _ (fun i j hij => by
    have hv : a + i.val = a + j.val := congrArg Fin.val hij
    exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]

theorem posBlock_mem_iff (N a b : Nat) (hab : a + b ≤ N) (x : Fin N) :
    x ∈ posBlock N a b hab ↔ a ≤ x.val ∧ x.val < a + b := by
  constructor
  · intro h
    obtain ⟨i, _, hEq⟩ := Finset.mem_image.mp h
    have hv : a + i.val = x.val := congrArg Fin.val hEq
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    refine Finset.mem_image.mpr ⟨⟨x.val - a, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    show a + (x.val - a) = x.val
    omega

/-- The lower endpoint never exceeds the upper one. -/
theorem blLo_le_blHi (N m r : Nat) (hm : m ≤ N) (hr : r ≤ N) :
    blLo N m r ≤ blHi N m r := by
  rw [blLo_def, blHi_def]
  omega

/-- The upper endpoint `min m r` of the admissible macrostate interval, as a
`BLState`. -/
def blStateHi (p : ExchangeAdmissible) : BLState p.N p.m p.r :=
  ⟨min p.m p.r, ⟨blLo_le_blHi p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN,
    Nat.le_refl _⟩⟩

@[simp] theorem blStateHi_val (p : ExchangeAdmissible) :
    (blStateHi p).val = min p.m p.r := rfl

/-- On the top fiber (`r ≤ m`): a pile whose marked count is `min m r = r`
contains every marked card. -/
theorem marked_subset_of_countInPile_hi (p : ExchangeAdmissible) (S : Membership p.N p.m)
    (hS : (S.1 ∩ markedSet p.N p.r p.hrN).card = min p.m p.r) (hrm : p.r ≤ p.m) :
    markedSet p.N p.r p.hrN ⊆ S.1 := by
  have hcard : (markedSet p.N p.r p.hrN).card ≤ (S.1 ∩ markedSet p.N p.r p.hrN).card := by
    rw [markedSet_card, hS, Nat.min_eq_right hrm]
  have hEq : S.1 ∩ markedSet p.N p.r p.hrN = markedSet p.N p.r p.hrN :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcard
  rw [← hEq]
  exact Finset.inter_subset_left

/-- On the top fiber (`m ≤ r`): a pile whose marked count is `min m r = m`
is contained in the marked set. -/
theorem subset_marked_of_countInPile_hi (p : ExchangeAdmissible) (S : Membership p.N p.m)
    (hS : (S.1 ∩ markedSet p.N p.r p.hrN).card = min p.m p.r) (hmr : p.m ≤ p.r) :
    S.1 ⊆ markedSet p.N p.r p.hrN := by
  have hSm : S.1.card = p.m := S.2
  have hcard : (S.1 ∩ markedSet p.N p.r p.hrN).card = S.1.card := by
    rw [hS, Nat.min_eq_left hmr, hSm]
  have hEq : S.1 ∩ markedSet p.N p.r p.hrN = S.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (Nat.le_of_eq hcard.symm)
  rw [← hEq]
  exact Finset.inter_subset_right

/-- On the top fiber, every signed-mode factor lies in `{0, 1}`: either the
A-partner is always in the pile (so the factor is `1 - 1_{B ∈ S} ≥ 0`) or
the B-partner is never in it (so the factor is `1_{A ∈ S} - 0 ≥ 0`).  Hence
the whole product is nonnegative. -/
theorem signedMode_nonneg_of_hi (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (S : Membership p.N p.m)
    (hcase : markedSet p.N p.r p.hrN ⊆ S.1 ∨ S.1 ⊆ markedSet p.N p.r p.hrN) :
    0 ≤ signedMode p.N p.r j p.hrN hj hjN S.1 := by
  unfold signedMode
  refine Finset.prod_nonneg (fun i _ => ?_)
  rcases hcase with hms | hS
  · have hvA : (pairA p.N p.r j p.hrN hj i).val = i.val := rfl
    have hmr : (pairA p.N p.r j p.hrN hj i).val < p.r := by omega
    have hA : pairA p.N p.r j p.hrN hj i ∈ S.1 := by
      have hmem : pairA p.N p.r j p.hrN hj i ∈ markedSet p.N p.r p.hrN := by
        rw [mem_markedSet_iff]
        exact hmr
      exact hms hmem
    simp only [signedModeFactor, ite_eq_left hA]
    split <;> norm_num
  · have hvB : (pairB p.N p.r j hjN i).val = p.r + i.val := rfl
    have hB : pairB p.N p.r j hjN i ∉ S.1 := by
      intro hBin
      have hmem : pairB p.N p.r j hjN i ∈ markedSet p.N p.r p.hrN := hS hBin
      have hmr : (pairB p.N p.r j hjN i).val < p.r := by
        rw [mem_markedSet_iff] at hmem
        exact hmem
      omega
    simp only [signedModeFactor, ite_eq_right hB]
    split <;> norm_num

/-- The block bound for the `r ≤ m` witness: `r + j + (m - r) ≤ N`. -/
theorem blWitness_hab (p : ExchangeAdmissible) (j : Nat) (hjmN : j ≤ p.N - p.m)
    (hrm : p.r ≤ p.m) : p.r + j + (p.m - p.r) ≤ p.N := by
  have hmn : p.m ≤ p.N := Nat.le_of_lt p.hmn
  omega

/-- The guide's witness for `r ≤ m`: the marked set together with the top
`m - r` positions past the B-block.  Every selected pair is split with the
A-partner in and the B-partner out, so the signed mode is `1`. -/
theorem signedMode_union_star_eq_one (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (hjmN : j ≤ p.N - p.m) (hrm : p.r ≤ p.m) :
    signedMode p.N p.r j p.hrN hj hjN
      (markedSet p.N p.r p.hrN ∪
        posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)) = 1 := by
  have hprod : ∀ i : Fin j,
      signedModeFactor p.N p.r j p.hrN hj hjN
        (markedSet p.N p.r p.hrN ∪
          posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)) i = 1 := by
    intro i
    have hvA : (pairA p.N p.r j p.hrN hj i).val = i.val := rfl
    have hvB : (pairB p.N p.r j hjN i).val = p.r + i.val := rfl
    have hA : pairA p.N p.r j p.hrN hj i ∈
        markedSet p.N p.r p.hrN ∪ posBlock p.N (p.r + j) (p.m - p.r)
          (blWitness_hab p j hjmN hrm) := by
      refine Finset.mem_union.mpr (Or.inl ?_)
      rw [mem_markedSet_iff]
      omega
    have hB : pairB p.N p.r j hjN i ∉
        markedSet p.N p.r p.hrN ∪ posBlock p.N (p.r + j) (p.m - p.r)
          (blWitness_hab p j hjmN hrm) := by
      rw [Finset.mem_union]
      intro h
      rcases h with hM | hP
      · rw [mem_markedSet_iff] at hM
        omega
      · rw [posBlock_mem_iff] at hP
        omega
    simp only [signedModeFactor, ite_eq_left hA, ite_eq_right hB, sub_zero]
  rw [signedMode]
  exact Finset.prod_eq_one (fun i _ => hprod i)

/-- The guide's witness for `m ≤ r`: the first `m` deck positions are an
`m`-subset of the marked set containing all `j` A-partners and no
B-partner, so the signed mode is `1`. -/
theorem signedMode_leftPositions_eq_one (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (hjm : j ≤ p.m) (hrm : p.m ≤ p.r) :
    signedMode p.N p.r j p.hrN hj hjN
      (leftPositions p.N p.m (Nat.le_of_lt p.hmn)) = 1 := by
  have hprod : ∀ i : Fin j,
      signedModeFactor p.N p.r j p.hrN hj hjN
        (leftPositions p.N p.m (Nat.le_of_lt p.hmn)) i = 1 := by
    intro i
    have hvA : (pairA p.N p.r j p.hrN hj i).val = i.val := rfl
    have hvB : (pairB p.N p.r j hjN i).val = p.r + i.val := rfl
    have hA : pairA p.N p.r j p.hrN hj i ∈
        leftPositions p.N p.m (Nat.le_of_lt p.hmn) := by
      rw [mem_leftPositions_iff]
      omega
    have hB : pairB p.N p.r j hjN i ∉
        leftPositions p.N p.m (Nat.le_of_lt p.hmn) := by
      intro h
      rw [mem_leftPositions_iff] at h
      omega
    simp only [signedModeFactor, ite_eq_left hA, ite_eq_right hB, sub_zero]
  rw [signedMode]
  exact Finset.prod_eq_one (fun i _ => hprod i)

/-- **The projected mode is nonzero at the top endpoint**: for every
`j ≤ min (min m (N-m)) (min r (N-r))`, the fiber average of the signed mode
over the top count fiber is at least `1 / #fiber > 0`. -/
theorem blProjectedMode_hi_pos (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hd : j ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))) :
    0 < blProjectedMode p j hj hjN (blStateHi p) := by
  have hjm : j ≤ p.m :=
    Nat.le_trans (Nat.le_trans hd (Nat.min_le_left _ _)) (Nat.min_le_left _ _)
  have hjmN : j ≤ p.N - p.m :=
    Nat.le_trans (Nat.le_trans hd (Nat.min_le_left _ _)) (Nat.min_le_right _ _)
  simp only [blProjectedMode, applyFn, uniformCountFiberMembership_mass_ite, blStateHi_val]
  -- Every summand is nonnegative on the top fiber.
  have hnonneg : ∀ S ∈ (Finset.univ : Finset (Membership p.N p.m)),
      0 ≤ (if countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN S = min p.m p.r
        then (1 : Rat) / ↑(countFiberMemb p.N p.m p.r p.hrN (blStateHi p)).card
        else 0) * signedMode p.N p.r j p.hrN hj hjN S.1 := by
    intro S _
    by_cases hcin : countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN S = min p.m p.r
    · rw [ite_eq_left hcin]
      refine mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _)) ?_
      rcases le_total p.r p.m with hrm | hmr
      · exact signedMode_nonneg_of_hi p j hj hjN S
          (Or.inl (marked_subset_of_countInPile_hi p S hcin hrm))
      · exact signedMode_nonneg_of_hi p j hj hjN S
          (Or.inr (subset_marked_of_countInPile_hi p S hcin hmr))
    · rw [ite_eq_right hcin]
      simp
  rcases le_total p.r p.m with hrm | hmr
  · -- Witness: marked ∪ top (m - r) positions past the B-block.
    have hcardU : (markedSet p.N p.r p.hrN ∪
        posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)).card = p.m := by
      have hdisj : Disjoint (markedSet p.N p.r p.hrN)
          (posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)) := by
        rw [Finset.disjoint_left]
        intro x hxM hxP
        rw [mem_markedSet_iff] at hxM
        rw [posBlock_mem_iff] at hxP
        omega
      rw [Finset.card_union_of_disjoint hdisj, markedSet_card, posBlock_card]
      omega
    have hkey : ((markedSet p.N p.r p.hrN ∪
        posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)) ∩
        markedSet p.N p.r p.hrN).card = min p.m p.r := by
      have habs : (markedSet p.N p.r p.hrN ∪
          posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm)) ∩
          markedSet p.N p.r p.hrN = markedSet p.N p.r p.hrN := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).2
        · intro hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hx⟩
      rw [habs, markedSet_card]
      exact (Nat.min_eq_right hrm).symm
    have hcin : countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN
        (⟨markedSet p.N p.r p.hrN ∪
          posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
          hcardU⟩ : Membership p.N p.m)
        = min p.m p.r := hkey
    have hmem : (⟨markedSet p.N p.r p.hrN ∪
        posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
        hcardU⟩ : Membership p.N p.m) ∈
        countFiberMemb p.N p.m p.r p.hrN (blStateHi p) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hkey
    have hcfpos : 0 < (countFiberMemb p.N p.m p.r p.hrN (blStateHi p)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    have hF : signedMode p.N p.r j p.hrN hj hjN
        (↑(⟨markedSet p.N p.r p.hrN ∪
          posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
          hcardU⟩ : Membership p.N p.m) : Finset (Fin p.N)) = 1 :=
      signedMode_union_star_eq_one p j hj hjN hjmN hrm
    have hterm : 0 < (if countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN
          (⟨markedSet p.N p.r p.hrN ∪
            posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
            hcardU⟩ : Membership p.N p.m)
          = min p.m p.r
        then (1 : Rat) / ↑(countFiberMemb p.N p.m p.r p.hrN (blStateHi p)).card
        else 0)
        * signedMode p.N p.r j p.hrN hj hjN
          (↑(⟨markedSet p.N p.r p.hrN ∪
            posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
            hcardU⟩ : Membership p.N p.m) : Finset (Fin p.N)) := by
      rw [ite_eq_left hcin, hF, mul_one]
      exact one_div_pos.mpr (Nat.cast_pos.mpr hcfpos)
    have hle := Finset.single_le_sum hnonneg
      (Finset.mem_univ (⟨markedSet p.N p.r p.hrN ∪
        posBlock p.N (p.r + j) (p.m - p.r) (blWitness_hab p j hjmN hrm),
        hcardU⟩ : Membership p.N p.m))
    exact lt_of_lt_of_le hterm hle
  · -- Witness: the first m deck positions.
    have hkey : (leftPositions p.N p.m (Nat.le_of_lt p.hmn) ∩
        markedSet p.N p.r p.hrN).card = min p.m p.r := by
      have hsub : leftPositions p.N p.m (Nat.le_of_lt p.hmn) ⊆
          markedSet p.N p.r p.hrN := by
        intro x hx
        rw [mem_leftPositions_iff] at hx
        rw [mem_markedSet_iff]
        omega
      have hEq : leftPositions p.N p.m (Nat.le_of_lt p.hmn) ∩
          markedSet p.N p.r p.hrN = leftPositions p.N p.m (Nat.le_of_lt p.hmn) := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).1
        · intro hx
          exact Finset.mem_inter.mpr ⟨hx, hsub hx⟩
      rw [hEq, leftPositions_card]
      exact (Nat.min_eq_left hmr).symm
    have hcin : countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN
        (⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
          leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m)
        = min p.m p.r := hkey
    have hmem : (⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
        leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m) ∈
        countFiberMemb p.N p.m p.r p.hrN (blStateHi p) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact hkey
    have hcfpos : 0 < (countFiberMemb p.N p.m p.r p.hrN (blStateHi p)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    have hF : signedMode p.N p.r j p.hrN hj hjN
        (↑(⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
          leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m) :
          Finset (Fin p.N)) = 1 :=
      signedMode_leftPositions_eq_one p j hj hjN hjm hmr
    have hterm : 0 < (if countInPileVal p.N p.m p.r (Nat.le_of_lt p.hmn) p.hrN
          (⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
            leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m)
          = min p.m p.r
        then (1 : Rat) / ↑(countFiberMemb p.N p.m p.r p.hrN (blStateHi p)).card
        else 0)
        * signedMode p.N p.r j p.hrN hj hjN
          (↑(⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
            leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m) :
            Finset (Fin p.N)) := by
      rw [ite_eq_left hcin, hF, mul_one]
      exact one_div_pos.mpr (Nat.cast_pos.mpr hcfpos)
    have hle := Finset.single_le_sum hnonneg
      (Finset.mem_univ (⟨leftPositions p.N p.m (Nat.le_of_lt p.hmn),
        leftPositions_card p.N p.m (Nat.le_of_lt p.hmn)⟩ : Membership p.N p.m))
    exact lt_of_lt_of_le hterm hle

/-- **Positive π-weighted norm-square**: the single positive endpoint term
of `blProjectedMode_hi_pos`, weighted by the strictly positive stationary
mass, makes the whole `weightedInner` sum strictly positive.  This is the
nonvanishing half of the eigenbasis program (guide §2.2): every projected
mode of degree `j ≤ min (min m (N-m)) (min r (N-r))` has
`⟨f_j, f_j⟩_π > 0`. -/
theorem weightedInner_blProjectedMode_self_pos (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hd : j ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))) :
    0 < weightedInner (blStationaryDist p)
      (blProjectedMode p j hj hjN) (blProjectedMode p j hj hjN) := by
  have hpos := blProjectedMode_hi_pos p j hj hjN hd
  have hterm : 0 < Dist.mass (blStationaryDist p) (blStateHi p)
      * blProjectedMode p j hj hjN (blStateHi p)
        * blProjectedMode p j hj hjN (blStateHi p) := by
    rw [mass_blStationaryDist]
    exact mul_pos (mul_pos (blStationary_pos p _) hpos) hpos
  have hle := Finset.single_le_sum
    (f := fun x => Dist.mass (blStationaryDist p) x
      * blProjectedMode p j hj hjN x * blProjectedMode p j hj hjN x)
    (fun x _ => by
      rw [mul_assoc]
      exact mul_nonneg (le_of_lt (blStationary_pos p x)) (mul_self_nonneg _))
    (Finset.mem_univ (blStateHi p))
  exact lt_of_lt_of_le hterm hle

end Nonvanishing

/-! ### Pairwise orthogonality through the `k = 1` kernel (guide §2.2)

Repeated eigenvalues do occur for general `k` (e.g. `N = 8, m = r = 4, k = 2`
has `lambda_1 = lambda_3 = 0`), so the distinct-eigenvalue orthogonality
argument cannot be run at the given `k`.  The resolution (strategy §2.3):
the projected modes and the stationary law do not depend on `k` at all (the
fiber formula contains no `k`; both k-congruences below are `rfl`), while
the `k = 1` ladder is strictly decreasing
(`blEigenvalue_one_sub_succ_pos`).  Running the self-adjointness identity at
the `k = 1` record therefore gives pairwise orthogonality of the modes for
EVERY admissible `k`, degenerate pairs included. -/

section OrthogonalityViaK1

/-- **k-independence of the projected modes** (guide §2.2): two admissible
records with the same pile parameters `(N, m, r)` give definitionally the
same mode function, for every exchange size. -/
theorem blProjectedMode_k_congr (N m r : Nat) (h0m : 0 < m) (hmn : m < N)
    (hrN : r ≤ N) (k k' : Nat) (hk0 : 0 < k) (hkm : k ≤ m) (hknm : k ≤ N - m)
    (hk'0 : 0 < k') (hk'm : k' ≤ m) (hk'nm : k' ≤ N - m)
    (j : Nat) (hj : j ≤ r) (hjN : r + j ≤ N) :
    blProjectedMode (ExchangeAdmissible.mk N m r k h0m hmn hrN hk0 hkm hknm)
        j hj hjN
      = blProjectedMode (ExchangeAdmissible.mk N m r k' h0m hmn hrN hk'0 hk'm
        hk'nm) j hj hjN :=
  rfl

/-- **k-independence of the stationary law**: the hypergeometric stationary
distribution depends only on `(N, m, r)`. -/
theorem blStationaryDist_k_congr (N m r : Nat) (h0m : 0 < m) (hmn : m < N)
    (hrN : r ≤ N) (k k' : Nat) (hk0 : 0 < k) (hkm : k ≤ m) (hknm : k ≤ N - m)
    (hk'0 : 0 < k') (hk'm : k' ≤ m) (hk'nm : k' ≤ N - m) :
    blStationaryDist (ExchangeAdmissible.mk N m r k h0m hmn hrN hk0 hkm hknm)
      = blStationaryDist (ExchangeAdmissible.mk N m r k' h0m hmn hrN hk'0
        hk'm hk'nm) :=
  rfl

/-- **Pairwise orthogonality below the projected degree**: for mode indices
`i < j <= d = min (min m (N-m)) (min r (N-r))`, the projected modes are
orthogonal in the stationary-weighted form, for EVERY admissible exchange
size `k` - degenerate eigenvalue pairs included.  Proof: run the
self-adjointness/detailed-balance identity at the `k = 1` record (legal
since both piles are nonempty), where the ladder `lambda_j(1)` is strictly
decreasing hence the eigenvalues are distinct; the modes and the stationary
law are `k`-independent. -/
theorem weightedInner_blProjectedMode_eq_zero_of_lt (p : ExchangeAdmissible)
    (i j : Nat) (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) (hij : i < j)
    (hjd : j ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))) :
    weightedInner (blStationaryDist p)
        (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 := by
  have h1m : 1 ≤ p.m := Nat.succ_le_of_lt p.h0m
  have h1N : 1 ≤ p.N - p.m := by omega
  have hmin : j ≤ min p.m (p.N - p.m) :=
    Nat.le_trans hjd (Nat.min_le_left _ _)
  exact weightedInner_blProjectedMode_eq_zero_of_ne
    ⟨p.N, p.m, p.r, 1, p.h0m, p.hmn, p.hrN, Nat.zero_lt_one, h1m, h1N⟩
    i j hi hiN hj hjN
    (blEigenvalue_one_ne_of_lt i j h1m h1N hij hmin)

/-- **Pairwise orthogonality at distinct indices within the degree**: the
unordered form of `weightedInner_blProjectedMode_eq_zero_of_lt`. -/
theorem weightedInner_blProjectedMode_eq_zero_of_ne_index (p : ExchangeAdmissible)
    (i j : Nat) (hi : i ≤ p.r) (hiN : p.r + i ≤ p.N)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (hij : i ≠ j) (hid : i ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)))
    (hjd : j ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))) :
    weightedInner (blStationaryDist p)
        (blProjectedMode p i hi hiN) (blProjectedMode p j hj hjN) = 0 := by
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact weightedInner_blProjectedMode_eq_zero_of_lt p i j hi hiN hj hjN hlt hjd
  · rw [weightedInner_comm]
    exact weightedInner_blProjectedMode_eq_zero_of_lt p j i hj hjN hi hiN hgt hid

end OrthogonalityViaK1

/-! ### Eigenbasis export (guide §2.2–§2.3)

The `d + 1` projected modes — `d = min (min m (N-m)) (min r (N-r))` the
projected degree — are bundled into one family indexed by `Fin (d+1)`.  A
Gram-matrix argument shows the family is linearly independent: pairing a
vanishing combination `∑_j g_j f_j = 0` with `f_i` and expanding bilinearity,
the off-diagonal inner products vanish (`weightedInner_blProjectedMode_eq_zero_of_ne_index`,
via the `k = 1` ladder, valid for every admissible `k`) while the diagonal
inner products are strictly positive (`weightedInner_blProjectedMode_self_pos`).
The macrostate function space has dimension exactly `d + 1`
(`blState_card_adm`), so the independent family also spans.  Together with
`blProjectedMode_eigen` this is a complete common eigenbasis of the macro
Bernoulli--Laplace exchange chain for EVERY admissible exchange size `k`,
degenerate eigenvalue pairs included. -/

section BasisExport

/-- The projected-mode index set `Fin (d+1)` is nonempty. -/
theorem blModeIndex_nonempty (p : ExchangeAdmissible) :
    Nonempty (Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) :=
  ⟨⟨0, by omega⟩⟩

/-- **Mode family** (guide §2.2): the `d + 1` projected modes bundled as a
single family indexed by `Fin (d+1)`, where
`d = min (min m (N-m)) (min r (N-r))` is the projected degree. -/
noncomputable def blProjectedModeFamily (p : ExchangeAdmissible) :
    Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)
      → (BLState p.N p.m p.r → Rat) :=
  fun j =>
    have hj : j.val ≤ p.r := by
      have := j.isLt
      omega
    have hjN : p.r + j.val ≤ p.N := by
      have hrN : p.r ≤ p.N := p.hrN
      have := j.isLt
      omega
    blProjectedMode p j.val hj hjN

/-- Boundary facts for every index of `blProjectedModeFamily`: the mode index
is admissible (`j ≤ r` and `r + j ≤ N`) and within the projected degree
(`j ≤ d`). -/
theorem blProjectedModeFamily_bounds (p : ExchangeAdmissible)
    (j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) :
    j.val ≤ p.r ∧ p.r + j.val ≤ p.N
      ∧ j.val ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) := by
  have hj : j.val ≤ p.r := by
    have := j.isLt
    omega
  have hjN : p.r + j.val ≤ p.N := by
    have hrN : p.r ≤ p.N := p.hrN
    have := j.isLt
    omega
  have hle : j.val ≤ min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) := by
    have := j.isLt
    omega
  exact ⟨hj, hjN, hle⟩

/-- **Linear independence** (guide §2.2): the `d + 1` projected modes are
linearly independent.  Gram argument: pair a vanishing combination
`∑_j g_j f_j = 0` with `f_i` and expand; the off-diagonal inner products
vanish by pairwise orthogonality (via the `k = 1` ladder, valid for every
admissible `k`), leaving `g i · ⟨f i, f i⟩_π = 0`, and the diagonal is
strictly positive at the hi state. -/
theorem blProjectedModeFamily_linearIndependent (p : ExchangeAdmissible) :
    LinearIndependent Rat (blProjectedModeFamily p) := by
  have hbounds := blProjectedModeFamily_bounds p
  rw [linearIndependent_iff_injective_fintypeLinearCombination]
  intro c1 c2 h
  have hsub : Fintype.linearCombination Rat (blProjectedModeFamily p) (c1 - c2) = 0 := by
    rw [map_sub, h]
    exact sub_self _
  -- Every diagonal coefficient kills: `g i * ⟨f i, f i⟩_π = 0`.
  have key : ∀ i : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1),
      (c1 - c2) i *
        weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p i) = 0 := by
    intro i
    -- Expand the pairing of `f i` with the (vanishing) combination into the
    -- Gram row `∑_j g j * ⟨f i, f j⟩_π`.
    have hexpand : weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
        (Fintype.linearCombination Rat (blProjectedModeFamily p) (c1 - c2))
        = ∑ j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1),
          (c1 - c2) j * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
            (blProjectedModeFamily p j) := by
      rw [Fintype.linearCombination_apply]
      simp only [weightedInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_congr rfl fun x _ => by ring
    -- Off-diagonal inner products vanish; only the diagonal term survives.
    have hdiag : ∀ j ∈ (Finset.univ : Finset
        (Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1))),
        j ≠ i →
        (c1 - c2) j * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p j) = 0 := by
      intro j _ hne
      have hz : weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p j) = 0 :=
        weightedInner_blProjectedMode_eq_zero_of_ne_index p i.val j.val
          (hbounds i).1 (hbounds i).2.1 (hbounds j).1 (hbounds j).2.1
          (Fin.val_ne_iff.mpr (Ne.symm hne)) (hbounds i).2.2 (hbounds j).2.2
      rw [hz]
      exact mul_zero _
    have hsum : ∑ j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1),
        (c1 - c2) j * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
          (blProjectedModeFamily p j) = 0 :=
      hexpand.symm.trans (by
        rw [hsub]
        simp only [weightedInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero])
    calc (c1 - c2) i * weightedInner (blStationaryDist p)
          (blProjectedModeFamily p i) (blProjectedModeFamily p i)
      _ = ∑ j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1),
          (c1 - c2) j * weightedInner (blStationaryDist p) (blProjectedModeFamily p i)
            (blProjectedModeFamily p j) :=
        (Finset.sum_eq_single i hdiag fun h => absurd (Finset.mem_univ i) h).symm
      _ = 0 := hsum
  -- The diagonal inner products are strictly positive, so every coefficient
  -- vanishes.
  have hzero : ∀ j : Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1),
      (c1 - c2) j = 0 := by
    intro j
    have hj := key j
    have hpos : 0 < weightedInner (blStationaryDist p) (blProjectedModeFamily p j)
        (blProjectedModeFamily p j) :=
      weightedInner_blProjectedMode_self_pos p j.val
        (hbounds j).1 (hbounds j).2.1 (hbounds j).2.2
    rcases mul_eq_zero.mp hj with hz | hz
    · exact hz
    · exact absurd hz (ne_of_gt hpos)
  funext j
  have hj : c1 j - c2 j = 0 := hzero j
  exact sub_eq_zero.mp hj

/-- The macrostate function space has finrank exactly `d + 1`, the number of
projected modes. -/
theorem blFinrank_functions (p : ExchangeAdmissible) :
    Module.finrank Rat (BLState p.N p.m p.r → Rat)
      = min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1 := by
  rw [Module.finrank_pi, blState_card_adm p]

/-- **Eigenbasis export** (guide §2.2): for every admissible exchange size
`k`, the `d + 1` projected modes form a basis of the macrostate function
space and a complete common eigenbasis of the macro Bernoulli--Laplace
exchange chain: each mode is an eigenfunction with Johnson eigenvalue
`blEigenvalue p.N p.m p.k j` (`blProjectedMode_eigen`), the modes are
pairwise stationary-orthogonal for every `k` (through the `k = 1` ladder),
and they span (`blProjectedMode_span_top`).  Degenerate eigenvalue pairs at
general `k` are resolved: the basis is indexed by mode, not by eigenvalue. -/
noncomputable def blProjectedModeBasis (p : ExchangeAdmissible) :
    Module.Basis (Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1)) Rat
      (BLState p.N p.m p.r → Rat) := by
  haveI := blModeIndex_nonempty p
  exact basisOfLinearIndependentOfCardEqFinrank (blProjectedModeFamily_linearIndependent p)
    (by rw [Fintype.card_fin, blFinrank_functions p])

/-- **Spanning** (guide §2.2): the `d + 1` linearly independent projected
modes span the whole macrostate function space — a dimension count
(`blFinrank_functions`), packaged in `blProjectedModeBasis`. -/
theorem blProjectedMode_span_top (p : ExchangeAdmissible) :
    Submodule.span Rat (Set.range (blProjectedModeFamily p)) = ⊤ := by
  have h := (blProjectedModeBasis p).span_eq
  simp only [blProjectedModeBasis, coe_basisOfLinearIndependentOfCardEqFinrank] at h
  exact h

end BasisExport

end FiniteDeck
end Shufflemath