module

public import Shufflemath.FiniteDeck.SignedPairSpectrum
public import Shufflemath.FiniteDeck.BLRefinement
public import Shufflemath.BernoulliLaplaceSpectrum
public import Shufflemath.Markov
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Signed-pair eigenfunctions meet the subset-exchange kernel

This module begins the proof of the microscopic eigenfunction identity of the
strategy guide §2.1: for `P = subsetExchangeMembershipKernel p` and the signed
mode `F_j`,

```
applyFn P F_j S = blEigenvalue p.N p.m p.k j * F_j S .
```

The first step is the *unsplit-pair cancellation* (Case 1): when some selected
pair is not split in `S`, the pair transposition `σ = swap (pairA i) (pairB i)`
fixes `S`, preserves the kernel row, and negates `F_j` at every destination.
Reindexing the finite expectation along the induced equivalence on
`Membership N m` then shows the expectation equals its negative, hence vanishes.

The building blocks here are the equivalence on `Membership N m` induced by a
card permutation, and the fact that a pair transposition fixes an unsplit
membership.
-/

/-- The equivalence on `Membership N m` induced by a permutation `σ` of the
cards: a membership is carried to the image of its card set under `σ`.  Since
`σ` is a bijection the image has the same cardinality, so the subtype is
preserved. -/
def membershipPermEquiv (N m : Nat) (σ : Equiv.Perm (Fin N)) :
    Membership N m ≃ Membership N m where
  toFun S := ⟨S.1.image σ, (Finset.card_image_of_injective S.1 σ.injective).trans S.2⟩
  invFun S := ⟨S.1.image σ.symm, (Finset.card_image_of_injective S.1 σ.symm.injective).trans S.2⟩
  left_inv S := Subtype.ext (by
    show (S.1.image σ).image σ.symm = S.1
    have hcomp : (σ.symm ∘ σ : Fin N → Fin N) = id := by
      funext x
      exact Equiv.symm_apply_apply σ x
    rw [Finset.image_image, hcomp, Finset.image_id])
  right_inv S := Subtype.ext (by
    show (S.1.image σ.symm).image σ = S.1
    have hcomp : (σ ∘ σ.symm : Fin N → Fin N) = id := by
      funext x
      exact Equiv.apply_symm_apply σ x
    rw [Finset.image_image, hcomp, Finset.image_id])

/-- The underlying card set of `membershipPermEquiv` applied to `S` is the image
of `S.1` under `σ`. -/
@[simp] theorem membershipPermEquiv_toFun_val (N m : Nat) (σ : Equiv.Perm (Fin N))
    (S : Membership N m) :
    (membershipPermEquiv N m σ S).1 = S.1.image σ := rfl

/-- A pair transposition fixes an unsplit card set: if the two partners of pair
`i` both lie in `S` or both lie outside `S`, then swapping them leaves `S`
unchanged. -/
theorem finset_image_swap_of_unsplit (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (i : Fin j) (S : Finset (Fin N))
    (hunsplit : (pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)) :
    S.image (Equiv.swap (pairA N r j hr hj i) (pairB N r j hjN i)) = S := by
  set a := pairA N r j hr hj i
  set b := pairB N r j hjN i
  set σ := Equiv.swap a b
  -- `σ` is an involution.
  have hσinv : Function.Involutive σ := by
    intro y
    by_cases hya : y = a
    · subst hya
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases hyb : y = b
      · subst hyb
        simp only [σ, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · have h1 : σ y = y := Equiv.swap_apply_of_ne_of_ne hya hyb
        exact (congrArg σ h1).trans h1
  apply Finset.ext
  intro x
  -- For an involution, `x ∈ S.image σ ↔ σ x ∈ S`.
  have hmem : x ∈ S.image σ ↔ σ x ∈ S := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have : σ x = y := (congrArg σ hxy.symm).trans (hσinv y)
      rw [this]
      exact hy
    · intro hx
      exact ⟨σ x, hx, hσinv x⟩
  rw [hmem]
  -- Reduce `σ x ∈ S ↔ x ∈ S` by cases on `x`.
  by_cases hxa : x = a
  · rw [hxa]
    have : σ a = b := by simp only [σ, Equiv.swap_apply_left]
    rw [this]
    exact hunsplit.symm
  · by_cases hxb : x = b
    · rw [hxb]
      have : σ b = a := by simp only [σ, Equiv.swap_apply_right]
      rw [this]
      exact hunsplit
    · have : σ x = x := Equiv.swap_apply_of_ne_of_ne hxa hxb
      rw [this]

/-- **Case 1 of the microscopic eigenfunction identity (unsplit-pair
cancellation).**  If the selected pair `i` is not split in `S`, the row
expectation of the signed mode `F_j` under the subset-exchange kernel
`P = subsetExchangeMembershipKernel p` vanishes.  The pair transposition fixes
`S`, preserves each kernel row, and negates `F_j` at every destination, so
reindexing the finite expectation along the induced equivalence shows it equals
its negative. -/
theorem applyFn_signedMode_of_unsplit_pair
    (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (i : Fin j) (S : Membership p.N p.m)
    (hunsplit : (pairA p.N p.r j p.hrN hj i ∈ S.1) ↔
      (pairB p.N p.r j hjN i ∈ S.1)) :
    applyFn (subsetExchangeMembershipKernel p)
      (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S = 0 := by
  set σ := Equiv.swap (pairA p.N p.r j p.hrN hj i) (pairB p.N p.r j hjN i)
  set e := membershipPermEquiv p.N p.m σ
  -- The transposition fixes the unsplit card set `S.1`.
  have hfix : S.1.image σ = S.1 :=
    finset_image_swap_of_unsplit p.N p.r j p.hrN hj hjN i S.1 hunsplit
  -- Each kernel row is invariant under the induced equivalence `e`.
  have hrow (T : Membership p.N p.m) :
      Dist.mass (subsetExchangeMembershipKernel p S) (e T) =
        Dist.mass (subsetExchangeMembershipKernel p S) T := by
    have hev := subsetExchangeKernel_equivariant p.N p.m p.k
      (Nat.le_of_lt p.hmn) p.hkm p.hknm σ S.1 T.1
    rw [hfix] at hev
    rw [subsetExchangeMembershipKernel_mass, membershipPermEquiv_toFun_val]
    exact hev
  -- The signed mode is negated by `e`.
  have hflip (T : Membership p.N p.m) :
      signedMode p.N p.r j p.hrN hj hjN (e T).1 =
        -signedMode p.N p.r j p.hrN hj hjN T.1 := by
    rw [membershipPermEquiv_toFun_val]
    exact signedMode_image_swap_neg p.N p.r j p.hrN hj hjN i T.1
  -- Reindex the expectation along `e`: row invariance + sign flip make the
  -- signed sum equal to its own negative.
  have href : (∑ y : Membership p.N p.m,
        Dist.mass (subsetExchangeMembershipKernel p S) (e y) *
          signedMode p.N p.r j p.hrN hj hjN (e y).1) =
      ∑ y : Membership p.N p.m,
        Dist.mass (subsetExchangeMembershipKernel p S) y *
          signedMode p.N p.r j p.hrN hj hjN y.1 :=
    Equiv.sum_comp e (fun T =>
      Dist.mass (subsetExchangeMembershipKernel p S) T *
        signedMode p.N p.r j p.hrN hj hjN T.1)
  dsimp only [applyFn]
  have hchain : (∑ y : Membership p.N p.m,
        Dist.mass (subsetExchangeMembershipKernel p S) y *
          signedMode p.N p.r j p.hrN hj hjN y.1) =
      -(∑ y : Membership p.N p.m,
        Dist.mass (subsetExchangeMembershipKernel p S) y *
          signedMode p.N p.r j p.hrN hj hjN y.1) := by
    calc (∑ y : Membership p.N p.m,
          Dist.mass (subsetExchangeMembershipKernel p S) y *
            signedMode p.N p.r j p.hrN hj hjN y.1)
        = ∑ y : Membership p.N p.m,
          Dist.mass (subsetExchangeMembershipKernel p S) (e y) *
            signedMode p.N p.r j p.hrN hj hjN (e y).1 := by
          rw [← href]
      _ = ∑ y : Membership p.N p.m,
          -(Dist.mass (subsetExchangeMembershipKernel p S) y *
            signedMode p.N p.r j p.hrN hj hjN y.1) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [hrow y, hflip y]
          ring
      _ = -(∑ y : Membership p.N p.m,
          Dist.mass (subsetExchangeMembershipKernel p S) y *
            signedMode p.N p.r j p.hrN hj hjN y.1) := by
          rw [Finset.sum_neg_distrib]
  linarith [hchain]

/-- **Reduction of an `ite`-supported row expectation to a filtered sum.**
If `f` is supported on the predicate `p` (i.e. `f y = ite (p y) (g y) 0`), then
the row expectation of `f` under `K` at `x` is the `p`-filtered sum of
`mass (K x) y * g y`.  This is the `ite`-form companion of
`subsetExchangeMembershipKernel_mass_ite`: the zero outside the support
contributes nothing, so the expectation can be computed over the support
alone. -/
theorem applyFn_ite_eq_sum_filter
    {alpha beta : Type*} (K : FiniteKernel alpha beta) [Fintype alpha] [Fintype beta]
    (f g : beta → Rat) (p : beta → Prop) [DecidablePred p]
    (hf : ∀ y, f y = if p y then g y else 0) (x : alpha) :
    applyFn K f x =
      (∑ y ∈ Finset.filter p (Finset.univ : Finset beta),
        Dist.mass (K x) y * g y) := by
  dsimp only [applyFn]
  have hconv : (∑ y : beta, Dist.mass (K x) y * f y) =
      ∑ y : beta, if p y then Dist.mass (K x) y * g y else 0 := by
    apply Finset.sum_congr rfl
    intro y _
    rw [hf y]
    by_cases h : p y
    · simp only [h, ite_true]
    · simp only [h, ite_false, mul_zero]
  rw [hconv, ← Finset.sum_filter]

/-- **Reduction of a constant-on-support row expectation.**  If `f` equals the
constant `c` on the support predicate `p` and vanishes outside it, then the row
expectation of `f` under `K` at `x` is `c` times the filtered mass of the
support. -/
theorem applyFn_ite_const_eq_sum_mass
    {alpha beta : Type*} (K : FiniteKernel alpha beta) [Fintype alpha] [Fintype beta]
    (f : beta → Rat) (c : Rat) (p : beta → Prop) [DecidablePred p]
    (hf : ∀ y, f y = if p y then c else 0) (x : alpha) :
    applyFn K f x =
      c * (∑ y ∈ Finset.filter p (Finset.univ : Finset beta), Dist.mass (K x) y) := by
  have h := applyFn_ite_eq_sum_filter K f (fun _ => c) p hf x
  rw [h]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- **Mass collapse for the subset-exchange kernel.**  The row expectation of
any function `f` under `P = subsetExchangeMembershipKernel p` at `S` is
`transitionDenominator⁻¹` times the sum of `f` over the reachable set
`ReachSet S`: outside `ReachSet S` the kernel mass is zero, and on it the mass
is the constant `transitionDenominator⁻¹ = (choose m k · choose (N-m) k)⁻¹`.
This is the mass-form input to both cases of the microscopic eigenfunction
identity. -/
theorem applyFn_subsetExchange_eq_reachSet_sum
    (p : ExchangeAdmissible) (f : Membership p.N p.m → Rat)
    (S : Membership p.N p.m) :
    applyFn (subsetExchangeMembershipKernel p) f S =
      (BernoulliLaplaceGeneral.transitionDenominator p.N p.m p.k : Rat)⁻¹ *
        ∑ T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S, f T := by
  dsimp only [applyFn]
  -- Pointwise: `mass * f = ite (T ∈ ReachSet S) (denominator⁻¹ * f T) 0`.
  have hpt (T : Membership p.N p.m) :
      Dist.mass (subsetExchangeMembershipKernel p S) T * f T =
        (if T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S
          then (BernoulliLaplaceGeneral.transitionDenominator p.N p.m p.k : Rat)⁻¹ *
            f T else 0) := by
    rw [subsetExchangeMembershipKernel_mass_ite]
    -- `mass_ite` produces the condition `S ∈ ReachSet T`; ReachSet symmetry
    -- identifies it with `T ∈ ReachSet S`, so split on the latter and let
    -- `simp` resolve both `ite` conditions in each case.
    have hsymm : (S ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm T) ↔
        (T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S) :=
      ReachSet_symm p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S T
    by_cases h : T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S
    · have hS : S ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm T := hsymm.mpr h
      simp [h, hS]
    · have hS : ¬ S ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm T :=
        mt hsymm.mp h
      simp [h, hS]
  rw [Finset.sum_congr rfl (fun T _ => hpt T), ← Finset.sum_filter]
  -- `univ.filter (· ∈ ReachSet S) = ReachSet S`.
  have hfilter : (Finset.univ : Finset (Membership p.N p.m)).filter
      (fun T => T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S) =
      ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S := by
    ext T
    simp
  rw [hfilter, ← Finset.mul_sum]

/-- **Pointwise factor flip (Case-2 core, pointwise form).**  If pair `i` is
split in both card sets `S` and `T`, its signed factor at `T` equals its factor
at `S` times `+1` when the pair is unchanged (the marked-partner membership is
the same in `S` and `T`) and `-1` when the pair is flipped (the memberships
differ).  Each factor is `±1` under the split hypotheses, so the sign is exact. -/
theorem signedModeFactor_eq_mul_flipSign (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S T : Finset (Fin N)) (i : Fin j)
    (hS : ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hT : ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    signedModeFactor N r j hr hj hjN T i =
      signedModeFactor N r j hr hj hjN S i *
        (if (pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S) then (1 : Rat) else -1) := by
  by_cases haS : pairA N r j hr hj i ∈ S
  · have hbS : pairB N r j hjN i ∉ S := fun hb => hS (by simp [haS, hb])
    by_cases haT : pairA N r j hr hj i ∈ T
    · have hbT : pairB N r j hjN i ∉ T := fun hb => hT (by simp [haT, hb])
      simp [signedModeFactor, haS, hbS, haT, hbT]
    · have hbT : pairB N r j hjN i ∈ T := by
        by_contra hb
        exact hT (by simp [haT, hb])
      simp [signedModeFactor, haS, hbS, haT, hbT]
  · have hbS : pairB N r j hjN i ∈ S := by
      by_contra hb
      exact hS (by simp [haS, hb])
    by_cases haT : pairA N r j hr hj i ∈ T
    · have hbT : pairB N r j hjN i ∉ T := fun hb => hT (by simp [haT, hb])
      simp [signedModeFactor, haS, hbS, haT, hbT]
    · have hbT : pairB N r j hjN i ∈ T := by
        by_contra hb
        exact hT (by simp [haT, hb])
      simp [signedModeFactor, haS, hbS, haT, hbT]

/-- Product of `±1` signs over a finset: the product of `ite (flip i) (-1) 1`
is `(-1)` raised to the number of flipped indices. -/
lemma prod_ite_neg_one {ι : Type*} (s : Finset ι) (flip : ι → Prop) [DecidablePred flip] :
    (∏ i ∈ s, if flip i then (-1 : Rat) else 1) =
      (-1 : Rat) ^ (s.filter flip).card := by
  classical
  calc (∏ i ∈ s, if flip i then (-1 : Rat) else 1)
      = (∏ i ∈ s.filter flip, (-1 : Rat)) *
          ∏ i ∈ s.filter (fun i => ¬ flip i), (1 : Rat) := by
          rw [← Finset.prod_filter_mul_prod_filter_not s flip
            (fun i => if flip i then (-1 : Rat) else 1)]
          have h1 : (∏ i ∈ s.filter flip, (if flip i then (-1 : Rat) else 1)) =
              ∏ i ∈ s.filter flip, (-1 : Rat) := by
            apply Finset.prod_congr rfl
            intro i hi
            have hfi : flip i := (Finset.mem_filter.mp hi).2
            simp [hfi]
          have h2 : (∏ i ∈ s.filter (fun i => ¬ flip i), (if flip i then (-1 : Rat) else 1)) =
              ∏ i ∈ s.filter (fun i => ¬ flip i), (1 : Rat) := by
            apply Finset.prod_congr rfl
            intro i hi
            have hfi : ¬ flip i := (Finset.mem_filter.mp hi).2
            simp [hfi]
          rw [h1, h2]
      _ = (-1 : Rat) ^ (s.filter flip).card * 1 := by
          rw [Finset.prod_const, Finset.prod_const_one]
      _ = (-1 : Rat) ^ (s.filter flip).card := by ring

/-- **Product-form flip (Case-2 core).**  If every selected pair is split in
both card sets `S` and `T`, the signed mode at `T` equals the signed mode at
`S` times `(-1)` raised to the number of pairs whose marked-partner membership
differs between `S` and `T` (the flip count).  Packages the pointwise factor
flip `signedModeFactor_eq_mul_flipSign` over all pairs. -/
theorem signedMode_eq_mul_pow_flipCount (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S T : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hT : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    signedMode N r j hr hj hjN T =
      signedMode N r j hr hj hjN S *
        (-1 : Rat) ^ (Finset.univ.filter
          (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)))).card := by
  have hfac (i : Fin j) :
      signedModeFactor N r j hr hj hjN T i =
        signedModeFactor N r j hr hj hjN S i *
          (if ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)) then (-1 : Rat) else 1) := by
    rw [signedModeFactor_eq_mul_flipSign N r j hr hj hjN S T i (hS i) (hT i)]
    by_cases h : (pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S) <;> simp [h]
  calc signedMode N r j hr hj hjN T
      = ∏ i : Fin j, signedModeFactor N r j hr hj hjN T i := rfl
    _ = ∏ i : Fin j, signedModeFactor N r j hr hj hjN S i *
          (if ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)) then (-1 : Rat) else 1) :=
          Finset.prod_congr rfl (fun i _ => hfac i)
    _ = (∏ i : Fin j, signedModeFactor N r j hr hj hjN S i) *
          ∏ i : Fin j, (if ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)) then (-1 : Rat) else 1) :=
          Finset.prod_mul_distrib
    _ = signedMode N r j hr hj hjN S *
          (-1 : Rat) ^ (Finset.univ.filter
            (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)))).card := by
          rw [prod_ite_neg_one (Finset.univ : Finset (Fin j))
            (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)))]
          rfl

/-- The `2j` cards of the selected pairs: the union of the marked partners
`pairA i` and the unmarked partners `pairB i` over all `i : Fin j`.  The
*unpaired* cards are the complement of this set within each pile. -/
def pairCards (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin j)).image (pairA N r j hr hj) ∪
    (Finset.univ : Finset (Fin j)).image (pairB N r j hjN)

theorem mem_pairCards (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (x : Fin N) :
    x ∈ pairCards N r j hr hj hjN ↔
      (∃ i : Fin j, pairA N r j hr hj i = x) ∨ (∃ i : Fin j, pairB N r j hjN i = x) := by
  simp [pairCards, Finset.mem_union, Finset.mem_image]

theorem pairA_injective (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) :
    Function.Injective (pairA N r j hr hj) := by
  intro i i' h
  have hv : (pairA N r j hr hj i).val = (pairA N r j hr hj i').val := congrArg Fin.val h
  exact Fin.eq_of_val_eq hv

theorem pairB_injective (N r j : Nat) (hjN : r + j ≤ N) :
    Function.Injective (pairB N r j hjN) := by
  intro i i' h
  have hv : (pairB N r j hjN i).val = (pairB N r j hjN i').val := congrArg Fin.val h
  have hv' : r + i.val = r + i'.val := hv
  exact Fin.eq_of_val_eq (Nat.add_left_cancel hv')

/-- No marked partner equals any unmarked partner: `pairA i` has value `< j ≤ r`
while `pairB i'` has value `≥ r`. -/
theorem pairA_ne_pairB_of_ne (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (i i' : Fin j) : pairA N r j hr hj i ≠ pairB N r j hjN i' := by
  intro h
  have h1 : (pairA N r j hr hj i).val = i.val := rfl
  have h2 : (pairB N r j hjN i').val = r + i'.val := rfl
  have hv : (pairA N r j hr hj i).val = (pairB N r j hjN i').val := congrArg Fin.val h
  rw [h1, h2] at hv
  have hlt : i.val < j := i.isLt
  omega

/-- The member of pair `i` lying in the pile `P` (well-defined when pair `i`
is split in `P`): `pairA i` if it is in `P`, else `pairB i`. -/
def pairInSet (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (P : Finset (Fin N)) (i : Fin j) : Fin N :=
  if pairA N r j hr hj i ∈ P then pairA N r j hr hj i else pairB N r j hjN i

theorem pairInSet_mem_pairCards (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) (i : Fin j) :
    pairInSet N r j hr hj hjN P i ∈ pairCards N r j hr hj hjN := by
  by_cases h : pairA N r j hr hj i ∈ P
  · have e : pairInSet N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairInSet, h]
    rw [e]
    exact (mem_pairCards N r j hr hj hjN _).mpr (Or.inl ⟨i, rfl⟩)
  · have e : pairInSet N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairInSet, h]
    rw [e]
    exact (mem_pairCards N r j hr hj hjN _).mpr (Or.inr ⟨i, rfl⟩)

/-- When pair `i` is split in `P`, `pairInSet` lands in `P`. -/
theorem pairInSet_mem_of_split (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) (i : Fin j)
    (hsp : ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    pairInSet N r j hr hj hjN P i ∈ P := by
  by_cases h : pairA N r j hr hj i ∈ P
  · simp [pairInSet, h]
  · have hb : pairB N r j hjN i ∈ P := by
      by_contra hb
      exact hsp (by simp [h, hb])
    simp [pairInSet, h, hb]

/-- `pairInSet` is injective: two pairs with the same `P`-side member must be
the same pair, since distinct pairs share no card (marked partners are
injective, unmarked partners are injective, and no marked partner equals an
unmarked one). -/
theorem pairInSet_injective (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (P : Finset (Fin N)) :
    Function.Injective (pairInSet N r j hr hj hjN P) := by
  intro i i' h
  by_cases hA : pairA N r j hr hj i ∈ P
  · have e : pairInSet N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairInSet, hA]
    by_cases hA' : pairA N r j hr hj i' ∈ P
    · have e' : pairInSet N r j hr hj hjN P i' = pairA N r j hr hj i' := by
        simp [pairInSet, hA']
      rw [e, e'] at h
      exact pairA_injective N r j hr hj h
    · have e' : pairInSet N r j hr hj hjN P i' = pairB N r j hjN i' := by
        simp [pairInSet, hA']
      rw [e, e'] at h
      exact absurd h (pairA_ne_pairB_of_ne N r j hr hj hjN i i')
  · have e : pairInSet N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairInSet, hA]
    by_cases hA' : pairA N r j hr hj i' ∈ P
    · have e' : pairInSet N r j hr hj hjN P i' = pairA N r j hr hj i' := by
        simp [pairInSet, hA']
      rw [e, e'] at h
      exact absurd h.symm (pairA_ne_pairB_of_ne N r j hr hj hjN i' i)
    · have e' : pairInSet N r j hr hj hjN P i' = pairB N r j hjN i' := by
        simp [pairInSet, hA']
      rw [e, e'] at h
      exact pairB_injective N r j hjN h

/-- When every pair is split in `P`, the pair cards inside `P` are exactly the
`j` values of `pairInSet`, so `(P ∩ pairCards).card = j`. -/
theorem card_inter_pairCards_of_split (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N))
    (hsplit : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    (P ∩ pairCards N r j hr hj hjN).card = j := by
  have hEq : P ∩ pairCards N r j hr hj hjN =
      (Finset.univ : Finset (Fin j)).image (pairInSet N r j hr hj hjN P) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases (mem_pairCards N r j hr hj hjN x).mp hx.2 with h | h
      · rcases h with ⟨i, hi⟩
        use i
        have hPai : pairA N r j hr hj i ∈ P := by rw [hi]; exact hx.1
        have e : pairInSet N r j hr hj hjN P i = pairA N r j hr hj i := by
          simp [pairInSet, hPai]
        rw [e, hi]
      · rcases h with ⟨i, hi⟩
        use i
        have hPbi : pairB N r j hjN i ∈ P := by rw [hi]; exact hx.1
        have hnp : pairA N r j hr hj i ∉ P :=
          fun hnp => (hsplit i) (Iff.intro (fun _ => hPbi) (fun _ => hnp))
        have e : pairInSet N r j hr hj hjN P i = pairB N r j hjN i := by
          simp [pairInSet, hnp]
        rw [e, hi]
    · intro hx
      rcases hx with ⟨i, hi⟩
      have hP : pairInSet N r j hr hj hjN P i ∈ P :=
        pairInSet_mem_of_split N r j hr hj hjN P i (hsplit i)
      have hC : pairInSet N r j hr hj hjN P i ∈ pairCards N r j hr hj hjN :=
        pairInSet_mem_pairCards N r j hr hj hjN P i
      rw [← hi]
      exact ⟨hP, hC⟩
  rw [hEq, Finset.card_image_of_injective _ (pairInSet_injective N r j hr hj hjN P),
    Finset.card_univ, Fintype.card_fin]

/-- The *unpaired* cards of a pile whose pairs are all split: `P \ pairCards`
has `P.card - j` elements. -/
theorem card_sdiff_pairCards (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (P : Finset (Fin N))
    (hsplit : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    (P \ pairCards N r j hr hj hjN).card = P.card - j := by
  have h1 : P \ pairCards N r j hr hj hjN = P \ (P ∩ pairCards N r j hr hj hjN) := by
    ext x
    simp
  rw [h1, Finset.card_sdiff]
  have h2 : (P ∩ pairCards N r j hr hj hjN) ∩ P = P ∩ pairCards N r j hr hj hjN := by
    ext x
    simp
  rw [h2, card_inter_pairCards_of_split N r j hr hj hjN P hsplit]

/-- The number of pairs *flipped* between `S` and `T`: those selected pairs
whose marked-partner membership differs.  Always at most `j`. -/
def flipCount (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N)) : Nat :=
  (Finset.univ.filter
    (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)))).card

theorem flipCount_le (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N)) : flipCount N r j hr hj hjN S T ≤ j := by
  have h1 : flipCount N r j hr hj hjN S T ≤ (Finset.univ : Finset (Fin j)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : (Finset.univ : Finset (Fin j)).card = j := by
    rw [Finset.card_univ, Fintype.card_fin]
  omega

/-- **Fiber regrouping of the flip-sign sum.**  Grouping the destinations by
their flip count and using `flipCount ≤ j`:

    ∑ T ∈ s, (-1)^(flipCount S T)
      = ∑ a ≤ j, (-1)^a · #{T ∈ s : flipCount S T = a}. -/
theorem sum_neg_one_pow_flipCount_eq_sum_range_mul_card
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (s : Finset (Finset (Fin N))) :
    ∑ T ∈ s, (-1 : Rat) ^ flipCount N r j hr hj hjN S T =
      ∑ a ∈ Finset.range (j + 1),
        (-1 : Rat) ^ a * (s.filter (fun T => flipCount N r j hr hj hjN S T = a)).card := by
  have hmaps : ∀ T ∈ s, flipCount N r j hr hj hjN S T ∈ Finset.range (j + 1) :=
    fun T _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (flipCount_le N r j hr hj hjN S T))
  calc ∑ T ∈ s, (-1 : Rat) ^ flipCount N r j hr hj hjN S T
      = ∑ a ∈ Finset.range (j + 1),
          ∑ T ∈ s with flipCount N r j hr hj hjN S T = a, (-1 : Rat) ^ flipCount N r j hr hj hjN S T :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ = ∑ a ∈ Finset.range (j + 1),
          ∑ T ∈ s with flipCount N r j hr hj hjN S T = a, (-1 : Rat) ^ a := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun T hT => ?_))
        rw [(Finset.mem_filter.mp hT).2]
    _ = ∑ a ∈ Finset.range (j + 1),
          (s.filter (fun T => flipCount N r j hr hj hjN S T = a)).card * (-1 : Rat) ^ a := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ a ∈ Finset.range (j + 1),
          (-1 : Rat) ^ a * (s.filter (fun T => flipCount N r j hr hj hjN S T = a)).card := by
        refine Finset.sum_congr rfl (fun a _ => mul_comm _ _)

/-- The *other* member of pair `i` relative to the pile `P`: the member not in
`P` when the pair is split in `P` (the marked partner if the unmarked one is in
`P`, and vice versa).  This is the card that enters `P` when the pair is
flipped. -/
def pairPartner (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (P : Finset (Fin N)) (i : Fin j) : Fin N :=
  if pairA N r j hr hj i ∈ P then pairB N r j hjN i else pairA N r j hr hj i

theorem pairPartner_mem_pairCards (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) (i : Fin j) :
    pairPartner N r j hr hj hjN P i ∈ pairCards N r j hr hj hjN := by
  by_cases h : pairA N r j hr hj i ∈ P
  · have e : pairPartner N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairPartner, h]
    rw [e]
    exact (mem_pairCards N r j hr hj hjN _).mpr (Or.inr ⟨i, rfl⟩)
  · have e : pairPartner N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairPartner, h]
    rw [e]
    exact (mem_pairCards N r j hr hj hjN _).mpr (Or.inl ⟨i, rfl⟩)

/-- When pair `i` is split in `P`, its partner (the member outside `P`) indeed
lies outside `P`. -/
theorem pairPartner_notMem_of_split (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) (i : Fin j)
    (hsp : ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    pairPartner N r j hr hj hjN P i ∉ P := by
  by_cases h : pairA N r j hr hj i ∈ P
  · have e : pairPartner N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairPartner, h]
    rw [e]
    intro hb
    exact hsp (by simp [h, hb])
  · have e : pairPartner N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairPartner, h]
    rw [e]
    exact h

/-- The two members of a split pair are distinct: the in-`P` member and the
out-of-`P` member are never the same card. -/
theorem pairInSet_ne_pairPartner_of_split (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) (i : Fin j)
    (hsp : ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    pairInSet N r j hr hj hjN P i ≠ pairPartner N r j hr hj hjN P i := by
  by_cases h : pairA N r j hr hj i ∈ P
  · have e1 : pairInSet N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairInSet, h]
    have e2 : pairPartner N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairPartner, h]
    rw [e1, e2]
    exact pairA_ne_pairB_of_ne N r j hr hj hjN i i
  · have e1 : pairInSet N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairInSet, h]
    have e2 : pairPartner N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairPartner, h]
    rw [e1, e2]
    intro heq
    exact pairA_ne_pairB_of_ne N r j hr hj hjN i i heq.symm

theorem pairPartner_injective (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N)) :
    Function.Injective (pairPartner N r j hr hj hjN P) := by
  intro i i' h
  by_cases hA : pairA N r j hr hj i ∈ P
  · have e : pairPartner N r j hr hj hjN P i = pairB N r j hjN i := by simp [pairPartner, hA]
    by_cases hA' : pairA N r j hr hj i' ∈ P
    · have e' : pairPartner N r j hr hj hjN P i' = pairB N r j hjN i' := by simp [pairPartner, hA']
      rw [e, e'] at h
      exact pairB_injective N r j hjN h
    · have e' : pairPartner N r j hr hj hjN P i' = pairA N r j hr hj i' := by simp [pairPartner, hA']
      rw [e, e'] at h
      exact absurd h.symm (pairA_ne_pairB_of_ne N r j hr hj hjN i' i)
  · have e : pairPartner N r j hr hj hjN P i = pairA N r j hr hj i := by simp [pairPartner, hA]
    by_cases hA' : pairA N r j hr hj i' ∈ P
    · have e' : pairPartner N r j hr hj hjN P i' = pairB N r j hjN i' := by simp [pairPartner, hA']
      rw [e, e'] at h
      exact absurd h (pairA_ne_pairB_of_ne N r j hr hj hjN i i')
    · have e' : pairPartner N r j hr hj hjN P i' = pairA N r j hr hj i' := by simp [pairPartner, hA']
      rw [e, e'] at h
      exact pairA_injective N r j hr hj h

/-- **Flip-set characterisation.**  When every pair is split in both `S` and
`T`, the flip count equals the number of pairs whose `S`-side member
(`pairInSet`) is absent from `T`: a split pair is flipped exactly when its
`S`-side member leaves, and that is exactly when the marked-partner
membership differs. -/
theorem flipCount_eq_card_pairInSet_filter
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hT : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    flipCount N r j hr hj hjN S T =
      (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T)).card := by
  have h : (Finset.univ.filter
      (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T) = (pairA N r j hr hj i ∈ S)))) =
      Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hflip
      by_cases hA : pairA N r j hr hj i ∈ S
      · have e : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA]
        rw [e]
        intro hAT
        exact hflip (by simp [hA, hAT])
      · have e : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hA]
        rw [e]
        have hAT : pairA N r j hr hj i ∈ T := by
          by_contra hAT
          exact hflip (by simp [hA, hAT])
        intro hBT
        exact hT i (by simp [hAT, hBT])
    · intro hnot
      by_cases hA : pairA N r j hr hj i ∈ S
      · have e : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA]
        rw [e] at hnot
        intro hEq
        exact hnot (by rw [hEq]; exact hA)
      · have e : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hA]
        rw [e] at hnot
        have hAT : pairA N r j hr hj i ∈ T := by
          by_contra hAT
          exact hT i (by simp [hAT, hnot])
        intro hEq
        exact hA (by rw [hEq] at hAT; exact hAT)
  rw [flipCount, h]

/-- If every pair is split in `P`, it is also split in the complement
`univ \ P`: a pair with exactly one member in `P` has exactly one member
outside. -/
theorem allPairs_split_compl (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (P : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ P) ↔ (pairB N r j hjN i ∈ P))) :
    ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ Finset.univ \ P) ↔
      (pairB N r j hjN i ∈ Finset.univ \ P)) := by
  intro i
  have h1 : (pairA N r j hr hj i ∈ Finset.univ \ P) ↔ ¬ (pairA N r j hr hj i ∈ P) := by
    simp [Finset.mem_sdiff]
  have h2 : (pairB N r j hjN i ∈ Finset.univ \ P) ↔ ¬ (pairB N r j hjN i ∈ P) := by
    simp [Finset.mem_sdiff]
  rw [h1, h2]
  intro h
  exact hS i (by tauto)

/-- Reconstruct the destination pile from a flip set `A` and free-card choices
`BL` (leaving) and `BR` (entering): remove the `S`-side members of the flipped
pairs and the free cards `BL` from `S`, then add the partners of the flipped
pairs and the free cards `BR`. -/
def reconstructPile (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (A : Finset (Fin j)) (BL BR : Finset (Fin N)) : Finset (Fin N) :=
  (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
    (A.image (pairPartner N r j hr hj hjN S) ∪ BR)

theorem pairInSet_image_subset (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (A : Finset (Fin j)) :
    A.image (pairInSet N r j hr hj hjN S) ⊆ S := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact pairInSet_mem_of_split N r j hr hj hjN S i (hS i)

theorem pairPartner_image_subset_compl (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r)
    (hjN : r + j ≤ N) (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (A : Finset (Fin j)) :
    A.image (pairPartner N r j hr hj hjN S) ⊆ Finset.univ \ S := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
    pairPartner_notMem_of_split N r j hr hj hjN S i (hS i)⟩

theorem reconstructPile_sdiff_left
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (A : Finset (Fin j)) (BL BR : Finset (Fin N))
    (hBL : BL ⊆ S \ pairCards N r j hr hj hjN)
    (hBR : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN) :
    S \ reconstructPile N r j hr hj hjN S A BL BR =
      A.image (pairInSet N r j hr hj hjN S) ∪ BL := by
  have hX : A.image (pairInSet N r j hr hj hjN S) ∪ BL ⊆ S := by
    apply Finset.union_subset
    · exact pairInSet_image_subset N r j hr hj hjN S hS A
    · intro x hx
      exact (Finset.mem_sdiff.mp (hBL hx)).1
  have hY : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
    apply Finset.union_subset
    · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
    · intro x hx
      exact (Finset.mem_sdiff.mp (hBR hx)).1
  ext x
  constructor
  · intro hx
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
    have hnx : x ∉ reconstructPile N r j hr hj hjN S A BL BR := (Finset.mem_sdiff.mp hx).2
    by_contra h
    exact hnx (show x ∈ reconstructPile N r j hr hj hjN S A BL BR from
      Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxS, h⟩)))
  · intro hx
    have hxS : x ∈ S := hX hx
    have hnxY : x ∉ A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
      fun hY' => (Finset.mem_sdiff.mp (hY hY')).2 hxS
    refine Finset.mem_sdiff.mpr ⟨hxS, ?_⟩
    intro hmem
    have hunion : x ∈ S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
        x ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR := by
      have : x ∈ (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) := hmem
      exact Finset.mem_union.mp this
    cases hunion with
    | inl h => exact (Finset.mem_sdiff.mp h).2 hx
    | inr h => exact hnxY h

theorem reconstructPile_sdiff_right
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (A : Finset (Fin j)) (BL BR : Finset (Fin N))
    (hBL : BL ⊆ S \ pairCards N r j hr hj hjN)
    (hBR : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN) :
    reconstructPile N r j hr hj hjN S A BL BR \ S =
      A.image (pairPartner N r j hr hj hjN S) ∪ BR := by
  have hY : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
    apply Finset.union_subset
    · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
    · intro x hx
      exact (Finset.mem_sdiff.mp (hBR hx)).1
  ext x
  constructor
  · intro hx
    have hnxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hmem : x ∈ reconstructPile N r j hr hj hjN S A BL BR := (Finset.mem_sdiff.mp hx).1
    have hunion : x ∈ S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
        x ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR := by
      have : x ∈ (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) := hmem
      exact Finset.mem_union.mp this
    cases hunion with
    | inl h =>
        have hxS : x ∈ S := (Finset.mem_sdiff.mp h).1
        contradiction
    | inr h => exact h
  · intro hx
    have hnxS : x ∉ S := (Finset.mem_sdiff.mp (hY hx)).2
    refine Finset.mem_sdiff.mpr ⟨?_, hnxS⟩
    show x ∈ (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
        (A.image (pairPartner N r j hr hj hjN S) ∪ BR)
    exact Finset.mem_union.mpr (Or.inr hx)

/-- **Reconstructed destination is reachable.**  Under the powerset-card
membership hypotheses (|A| = a, |BL| = |BR| = k - a, a ≤ k), the leaving and
entering sets of the reconstructed pile each have size `k`:

    #(S \ reconstructPile) = #(reconstructPile \ S) = k.

The leaving part is `pairInSet(A) ∪ BL` (disjoint, sizes a and k-a), the
entering part is `pairPartner(A) ∪ BR` (disjoint, sizes a and k-a). -/
theorem reconstructPile_reach
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (hScard : S.card = m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (a : Nat) (ha : a ≤ k)
    (A : Finset (Fin j)) (hA : A ∈ Finset.powersetCard a Finset.univ)
    (BL : Finset (Fin N))
    (hBL : BL ∈ Finset.powersetCard (k - a) (S \ pairCards N r j hr hj hjN))
    (BR : Finset (Fin N))
    (hBR : BR ∈ Finset.powersetCard (k - a) ((Finset.univ \ S) \ pairCards N r j hr hj hjN)) :
    (S \ reconstructPile N r j hr hj hjN S A BL BR).card = k ∧
    (reconstructPile N r j hr hj hjN S A BL BR \ S).card = k := by
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := (Finset.mem_powersetCard.mp hBL).1
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN :=
    (Finset.mem_powersetCard.mp hBR).1
  have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
  have hBLcard : BL.card = k - a := (Finset.mem_powersetCard.mp hBL).2
  have hBRcard : BR.card = k - a := (Finset.mem_powersetCard.mp hBR).2
  have hdisjL : Disjoint (A.image (pairInSet N r j hr hj hjN S)) BL := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx1
    have hpc : pairInSet N r j hr hj hjN S i ∈ pairCards N r j hr hj hjN :=
      pairInSet_mem_pairCards N r j hr hj hjN S i
    have hBLx : x ∈ S \ pairCards N r j hr hj hjN := hBLsub hx2
    rw [hi] at hpc
    exact (Finset.mem_sdiff.mp hBLx).2 hpc
  have hdisjR : Disjoint (A.image (pairPartner N r j hr hj hjN S)) BR := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx1
    have hpc : pairPartner N r j hr hj hjN S i ∈ pairCards N r j hr hj hjN :=
      pairPartner_mem_pairCards N r j hr hj hjN S i
    have hBRx : x ∈ (Finset.univ \ S) \ pairCards N r j hr hj hjN := hBRsub hx2
    rw [hi] at hpc
    exact (Finset.mem_sdiff.mp hBRx).2 hpc
  constructor
  · rw [reconstructPile_sdiff_left N r j hr hj hjN S hS A BL BR hBLsub hBRsub,
      Finset.card_union_of_disjoint hdisjL,
      Finset.card_image_of_injective _ (pairInSet_injective N r j hr hj hjN S),
      hAcard, hBLcard]
    omega
  · rw [reconstructPile_sdiff_right N r j hr hj hjN S hS A BL BR hBLsub hBRsub,
      Finset.card_union_of_disjoint hdisjR,
      Finset.card_image_of_injective _ (pairPartner_injective N r j hr hj hjN S),
      hAcard, hBRcard]
    omega

/-- **Reconstructed pile has size `m`.**  The reconstructed destination is a
valid membership: its cardinality is `m`, since it is the disjoint union of
`S \ (pairInSet(A) ∪ BL)` (size `m - k`) and `pairPartner(A) ∪ BR` (size `k`). -/
theorem reconstructPile_card
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (hScard : S.card = m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (a : Nat) (ha : a ≤ k)
    (A : Finset (Fin j)) (hA : A ∈ Finset.powersetCard a Finset.univ)
    (BL : Finset (Fin N))
    (hBL : BL ∈ Finset.powersetCard (k - a) (S \ pairCards N r j hr hj hjN))
    (BR : Finset (Fin N))
    (hBR : BR ∈ Finset.powersetCard (k - a) ((Finset.univ \ S) \ pairCards N r j hr hj hjN)) :
    (reconstructPile N r j hr hj hjN S A BL BR).card = m := by
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := (Finset.mem_powersetCard.mp hBL).1
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN :=
    (Finset.mem_powersetCard.mp hBR).1
  rcases reconstructPile_reach N m k hm hk hkm r j hr hj hjN S hScard hS a ha A hA BL hBL BR hBR
    with ⟨hreachL, hreachR⟩
  have hXcard : (A.image (pairInSet N r j hr hj hjN S) ∪ BL).card = k := by
    have hsl : S \ reconstructPile N r j hr hj hjN S A BL BR =
        A.image (pairInSet N r j hr hj hjN S) ∪ BL :=
      reconstructPile_sdiff_left N r j hr hj hjN S hS A BL BR hBLsub hBRsub
    rw [← hsl]
    exact hreachL
  have hYcard : (A.image (pairPartner N r j hr hj hjN S) ∪ BR).card = k := by
    have hsr : reconstructPile N r j hr hj hjN S A BL BR \ S =
        A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
      reconstructPile_sdiff_right N r j hr hj hjN S hS A BL BR hBLsub hBRsub
    rw [← hsr]
    exact hreachR
  have hXsubS : A.image (pairInSet N r j hr hj hjN S) ∪ BL ⊆ S := by
    apply Finset.union_subset
    · exact pairInSet_image_subset N r j hr hj hjN S hS A
    · intro y hy
      exact (Finset.mem_sdiff.mp (hBLsub hy)).1
  have hdisj : Disjoint (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL))
      (A.image (pairPartner N r j hr hj hjN S) ∪ BR) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxS : x ∈ S := (Finset.mem_sdiff.mp hx1).1
    have hYsub : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
      apply Finset.union_subset
      · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
      · intro y hy
        exact (Finset.mem_sdiff.mp (hBRsub hy)).1
    exact (Finset.mem_sdiff.mp (hYsub hx2)).2 hxS
  have hrecon : reconstructPile N r j hr hj hjN S A BL BR =
      (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
      (A.image (pairPartner N r j hr hj hjN S) ∪ BR) := rfl
  rw [hrecon, Finset.card_union_of_disjoint hdisj,
    Finset.card_sdiff_of_subset hXsubS, hYcard, hScard, hXcard]
  exact Nat.sub_add_cancel hk

/-- **Reconstructed pile splits every pair.**  For a flip set `A` and free-card
choices, the reconstructed destination has every selected pair split: a pair in
`A` has its `S`-side member removed and its partner added, a pair outside `A`
keeps its `S`-side member and excludes its partner.  In both cases the two
members of the pair lie on opposite sides of the reconstructed pile. -/
theorem reconstructPile_split
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (hScard : S.card = m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (a : Nat) (ha : a ≤ k)
    (A : Finset (Fin j)) (hA : A ∈ Finset.powersetCard a Finset.univ)
    (BL : Finset (Fin N))
    (hBL : BL ∈ Finset.powersetCard (k - a) (S \ pairCards N r j hr hj hjN))
    (BR : Finset (Fin N))
    (hBR : BR ∈ Finset.powersetCard (k - a) ((Finset.univ \ S) \ pairCards N r j hr hj hjN)) :
    ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ reconstructPile N r j hr hj hjN S A BL BR) ↔
      (pairB N r j hjN i ∈ reconstructPile N r j hr hj hjN S A BL BR)) := by
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := (Finset.mem_powersetCard.mp hBL).1
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN :=
    (Finset.mem_powersetCard.mp hBR).1
  intro i
  by_cases hiA : i ∈ A
  · -- pair i is flipped: pairInSet leaves, pairPartner enters
    have hpout : pairPartner N r j hr hj hjN S i ∈ reconstructPile N r j hr hj hjN S A BL BR :=
      Finset.mem_union.mpr (Or.inr
        (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩))))
    have hpin : pairInSet N r j hr hj hjN S i ∉ reconstructPile N r j hr hj hjN S A BL BR := by
      intro hmem
      have hunion : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
          pairInSet N r j hr hj hjN S i ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
        Finset.mem_union.mp (show pairInSet N r j hr hj hjN S i ∈
          (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) from hmem)
      cases hunion with
      | inl h =>
          exact (Finset.mem_sdiff.mp h).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)))
      | inr h =>
          have hYsub : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
            apply Finset.union_subset
            · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
            · intro y hy
              exact (Finset.mem_sdiff.mp (hBRsub hy)).1
          exact (Finset.mem_sdiff.mp (hYsub h)).2
            (pairInSet_mem_of_split N r j hr hj hjN S i (hS i))
    by_cases hA' : pairA N r j hr hj i ∈ S
    · have e1 : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA']
      have e2 : pairPartner N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairPartner, hA']
      rw [e1] at hpin
      rw [e2] at hpout
      intro h
      exact hpin (h.mpr hpout)
    · have e1 : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hA']
      have e2 : pairPartner N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairPartner, hA']
      rw [e1] at hpin
      rw [e2] at hpout
      intro h
      exact hpin (h.mp hpout)
  · -- pair i is not flipped: pairInSet stays, pairPartner leaves
    have hpinS : pairInSet N r j hr hj hjN S i ∈ S :=
      pairInSet_mem_of_split N r j hr hj hjN S i (hS i)
    have hnotImg : pairInSet N r j hr hj hjN S i ∉ A.image (pairInSet N r j hr hj hjN S) := by
      intro him
      obtain ⟨i', hiA', hi'⟩ := Finset.mem_image.mp him
      have hii : i' = i := pairInSet_injective N r j hr hj hjN S hi'
      rw [hii] at hiA'
      exact hiA hiA'
    have hnotBL : pairInSet N r j hr hj hjN S i ∉ BL := by
      intro hBLi
      have hsb : pairInSet N r j hr hj hjN S i ∈ S \ pairCards N r j hr hj hjN := hBLsub hBLi
      exact (Finset.mem_sdiff.mp hsb).2 (pairInSet_mem_pairCards N r j hr hj hjN S i)
    have hpin : pairInSet N r j hr hj hjN S i ∈ reconstructPile N r j hr hj hjN S A BL BR := by
      have hkept : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) :=
        Finset.mem_sdiff.mpr ⟨hpinS, fun h =>
          Or.elim (Finset.mem_union.mp h) (hnotImg) (hnotBL)⟩
      exact Finset.mem_union.mpr (Or.inl hkept)
    have hnotP : pairPartner N r j hr hj hjN S i ∉
        A.image (pairPartner N r j hr hj hjN S) := by
      intro him
      obtain ⟨i', hiA', hi'⟩ := Finset.mem_image.mp him
      have hii : i' = i := pairPartner_injective N r j hr hj hjN S hi'
      rw [hii] at hiA'
      exact hiA hiA'
    have hnotBR : pairPartner N r j hr hj hjN S i ∉ BR := by
      intro hBRi
      have hsb : pairPartner N r j hr hj hjN S i ∈
        (Finset.univ \ S) \ pairCards N r j hr hj hjN := hBRsub hBRi
      exact (Finset.mem_sdiff.mp hsb).2 (pairPartner_mem_pairCards N r j hr hj hjN S i)
    have hpout : pairPartner N r j hr hj hjN S i ∉ reconstructPile N r j hr hj hjN S A BL BR := by
      intro hmem
      have hunion : pairPartner N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
          pairPartner N r j hr hj hjN S i ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
        Finset.mem_union.mp (show pairPartner N r j hr hj hjN S i ∈
          (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) from hmem)
      cases hunion with
      | inl h =>
          exact pairPartner_notMem_of_split N r j hr hj hjN S i (hS i)
            ((Finset.mem_sdiff.mp h).1)
      | inr h =>
          exact Or.elim (Finset.mem_union.mp h) hnotP hnotBR
    by_cases hA' : pairA N r j hr hj i ∈ S
    · have e1 : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA']
      have e2 : pairPartner N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairPartner, hA']
      rw [e1] at hpin
      rw [e2] at hpout
      intro h
      exact hpout (h.mp hpin)
    · have e1 : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hA']
      have e2 : pairPartner N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairPartner, hA']
      rw [e1] at hpin
      rw [e2] at hpout
      intro h
      exact hpout (h.mpr hpin)

/-- **Reconstructed flip count is `a`.**  The number of pairs flipped between
`S` and the reconstruction equals `|A| = a`: a pair is flipped exactly when its
`S`-side member `pairInSet` is absent from the reconstruction, and that happens
exactly for the pairs in `A`. -/
theorem reconstructPile_flipCount
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (hScard : S.card = m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (a : Nat) (ha : a ≤ k)
    (A : Finset (Fin j)) (hA : A ∈ Finset.powersetCard a Finset.univ)
    (BL : Finset (Fin N))
    (hBL : BL ∈ Finset.powersetCard (k - a) (S \ pairCards N r j hr hj hjN))
    (BR : Finset (Fin N))
    (hBR : BR ∈ Finset.powersetCard (k - a) ((Finset.univ \ S) \ pairCards N r j hr hj hjN)) :
    flipCount N r j hr hj hjN S (reconstructPile N r j hr hj hjN S A BL BR) = a := by
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := (Finset.mem_powersetCard.mp hBL).1
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN :=
    (Finset.mem_powersetCard.mp hBR).1
  have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
  have hsplitR := reconstructPile_split N m k hm hk hkm r j hr hj hjN S hScard hS a ha A hA BL hBL BR hBR
  -- membership characterisation of the flip set
  have hmem_iff (i : Fin j) :
      pairInSet N r j hr hj hjN S i ∉ reconstructPile N r j hr hj hjN S A BL BR ↔ i ∈ A := by
    constructor
    · intro hnot
      by_contra hiA
      -- i ∉ A ⇒ pairInSet stays in the reconstruction
      have hpinS : pairInSet N r j hr hj hjN S i ∈ S :=
        pairInSet_mem_of_split N r j hr hj hjN S i (hS i)
      have hnotImg : pairInSet N r j hr hj hjN S i ∉
          A.image (pairInSet N r j hr hj hjN S) := by
        intro him
        obtain ⟨i', hiA', hi'⟩ := Finset.mem_image.mp him
        have hii : i' = i := pairInSet_injective N r j hr hj hjN S hi'
        rw [hii] at hiA'
        exact hiA hiA'
      have hnotBL : pairInSet N r j hr hj hjN S i ∉ BL := by
        intro hBLi
        have hsb : pairInSet N r j hr hj hjN S i ∈ S \ pairCards N r j hr hj hjN := hBLsub hBLi
        exact (Finset.mem_sdiff.mp hsb).2 (pairInSet_mem_pairCards N r j hr hj hjN S i)
      have hkept : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) :=
        Finset.mem_sdiff.mpr ⟨hpinS, fun h => Or.elim (Finset.mem_union.mp h) hnotImg hnotBL⟩
      exact hnot (Finset.mem_union.mpr (Or.inl hkept))
    · intro hiA
      intro hmem
      have hunion : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
          pairInSet N r j hr hj hjN S i ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
        Finset.mem_union.mp (show pairInSet N r j hr hj hjN S i ∈
          (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) from hmem)
      cases hunion with
      | inl h =>
          exact (Finset.mem_sdiff.mp h).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)))
      | inr h =>
          have hYsub : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
            apply Finset.union_subset
            · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
            · intro y hy
              exact (Finset.mem_sdiff.mp (hBRsub hy)).1
          exact (Finset.mem_sdiff.mp (hYsub h)).2
            (pairInSet_mem_of_split N r j hr hj hjN S i (hS i))
  have hfilter : Finset.univ.filter (fun i : Fin j =>
      pairInSet N r j hr hj hjN S i ∉ reconstructPile N r j hr hj hjN S A BL BR) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem_iff i
  rw [flipCount_eq_card_pairInSet_filter N r j hr hj hjN S
      (reconstructPile N r j hr hj hjN S A BL BR) hS hsplitR, hfilter, hAcard]

/-- **Departure decomposition (D1).**  When every pair is split in both `S` and
`T`, the pair cards that leave `S` are exactly the `S`-side members of the
flipped pairs:

    (S \ T) ∩ pairCards = (univ.filter (pairInSet S · ∉ T)).image (pairInSet S).

A pair card in `S \ T` is the `S`-side member of a pair whose `S`-side member
is absent from `T`, i.e. a flipped pair; conversely each flipped pair's
`S`-side member leaves. -/
theorem sdiff_inter_pairCards_eq_image
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hT : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    (S \ T) ∩ pairCards N r j hr hj hjN =
      (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T)).image
        (pairInSet N r j hr hj hjN S) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hxS, hxT⟩, hpc⟩
    rcases (mem_pairCards N r j hr hj hjN x).mp hpc with h | h
    · rcases h with ⟨i, hi⟩
      use i
      constructor
      · have hA : pairA N r j hr hj i ∈ S := by rw [hi]; exact hxS
        have e : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA]
        rw [e]
        intro hT'
        rw [hi] at hT'
        exact hxT hT'
      · have hA : pairA N r j hr hj i ∈ S := by rw [hi]; exact hxS
        have e : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA]
        rw [e, hi]
    · rcases h with ⟨i, hi⟩
      use i
      constructor
      · have hB : pairB N r j hjN i ∈ S := by rw [hi]; exact hxS
        have hAn : pairA N r j hr hj i ∉ S := fun hA => hS i (by simp [hA, hB])
        have e : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hAn]
        rw [e]
        intro hT'
        rw [hi] at hT'
        exact hxT hT'
      · have hB : pairB N r j hjN i ∈ S := by rw [hi]; exact hxS
        have hAn : pairA N r j hr hj i ∉ S := fun hA => hS i (by simp [hA, hB])
        have e : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hAn]
        rw [e, hi]
  · rintro ⟨i, hnot, hi⟩
    have hxS : pairInSet N r j hr hj hjN S i ∈ S :=
      pairInSet_mem_of_split N r j hr hj hjN S i (hS i)
    have hpc : pairInSet N r j hr hj hjN S i ∈ pairCards N r j hr hj hjN :=
      pairInSet_mem_pairCards N r j hr hj hjN S i
    rw [← hi]
    exact ⟨⟨hxS, hnot⟩, hpc⟩

/-- **Arrival decomposition (D2).**  When every pair is split in both `S` and
`T`, the pair cards entering `T` are exactly the partners of the flipped pairs:

    (T \ S) ∩ pairCards = (univ.filter (pairInSet S · ∉ T)).image (pairPartner S).

A pair card in `T \ S` is the partner (the non-`S`-side member) of a flipped
pair; conversely each flipped pair's partner enters. -/
theorem sdiff_inter_pairCards_eq_image_partner
    (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hT : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    (T \ S) ∩ pairCards N r j hr hj hjN =
      (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T)).image
        (pairPartner N r j hr hj hjN S) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hxT, hxS⟩, hpc⟩
    rcases (mem_pairCards N r j hr hj hjN x).mp hpc with h | h
    · rcases h with ⟨i, hi⟩
      use i
      constructor
      · have hAn : pairA N r j hr hj i ∉ S := by rw [hi]; exact hxS
        have e : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hAn]
        have hpairA_T : pairA N r j hr hj i ∈ T := by rw [hi]; exact hxT
        have hpairB_notT : pairB N r j hjN i ∉ T :=
          fun hB => hT i (by simp [hpairA_T, hB])
        rw [e]
        exact hpairB_notT
      · have hAn : pairA N r j hr hj i ∉ S := by rw [hi]; exact hxS
        have e : pairPartner N r j hr hj hjN S i = pairA N r j hr hj i :=
          by simp [pairPartner, hAn]
        rw [e, hi]
    · rcases h with ⟨i, hi⟩
      use i
      constructor
      · have hBn : pairB N r j hjN i ∉ S := by rw [hi]; exact hxS
        have hpairA_S : pairA N r j hr hj i ∈ S := by
          by_contra hA
          have hiff : (pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S) := by
            constructor <;> intro h <;> contradiction
          exact hS i hiff
        have e : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i :=
          by simp [pairInSet, hpairA_S]
        have hpairB_T : pairB N r j hjN i ∈ T := by rw [hi]; exact hxT
        have hpairA_notT : pairA N r j hr hj i ∉ T :=
          fun hA => hT i (by simp [hA, hpairB_T])
        rw [e]
        exact hpairA_notT
      · have hBn : pairB N r j hjN i ∉ S := by rw [hi]; exact hxS
        have hpairA_S : pairA N r j hr hj i ∈ S := by
          by_contra hA
          have hiff : (pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S) := by
            constructor <;> intro h <;> contradiction
          exact hS i hiff
        have e : pairPartner N r j hr hj hjN S i = pairB N r j hjN i :=
          by simp [pairPartner, hpairA_S]
        rw [e, hi]
  · rintro ⟨i, hnot, hi⟩
    have hxS : pairPartner N r j hr hj hjN S i ∉ S :=
      pairPartner_notMem_of_split N r j hr hj hjN S i (hS i)
    have hpc : pairPartner N r j hr hj hjN S i ∈ pairCards N r j hr hj hjN :=
      pairPartner_mem_pairCards N r j hr hj hjN S i
    have hpinS_notT : pairInSet N r j hr hj hjN S i ∉ T := hnot
    have hxT : pairPartner N r j hr hj hjN S i ∈ T := by
      by_cases hA' : pairA N r j hr hj i ∈ S
      · have e1 : pairInSet N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairInSet, hA']
        have e2 : pairPartner N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairPartner, hA']
        have hpairA_notT : pairA N r j hr hj i ∉ T := by rw [← e1]; exact hpinS_notT
        have hpairB_T : pairB N r j hjN i ∈ T := by
          by_contra hB
          have hiff : (pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T) := by
            constructor <;> intro h <;> contradiction
          exact hT i hiff
        rw [e2]
        exact hpairB_T
      · have e1 : pairInSet N r j hr hj hjN S i = pairB N r j hjN i := by simp [pairInSet, hA']
        have e2 : pairPartner N r j hr hj hjN S i = pairA N r j hr hj i := by simp [pairPartner, hA']
        have hpairB_notT : pairB N r j hjN i ∉ T := by rw [← e1]; exact hpinS_notT
        have hpairA_T : pairA N r j hr hj i ∈ T := by
          by_contra hA
          have hiff : (pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T) := by
            constructor <;> intro h <;> contradiction
          exact hT i hiff
        rw [e2]
        exact hpairA_T
    rw [← hi]
    exact ⟨⟨hxT, hxS⟩, hpc⟩

/-- Splitting is preserved under complement: if every pair is split in `S`, it is
also split in `univ \ S`. -/
theorem split_compl_of_split (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S))) :
    ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ Finset.univ \ S) ↔
      (pairB N r j hjN i ∈ Finset.univ \ S)) := by
  intro i
  have hA : (pairA N r j hr hj i ∈ Finset.univ \ S) ↔ (pairA N r j hr hj i ∉ S) := by simp
  have hB : (pairB N r j hjN i ∈ Finset.univ \ S) ↔ (pairB N r j hjN i ∉ S) := by simp
  rw [hA, hB]
  intro h
  exact hS i (by tauto)

/-- The unpaired cards of a split pile: `S \ pairCards` has `S.card - j` elements. -/
theorem card_freeS (N r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S))) :
    (S \ pairCards N r j hr hj hjN).card = S.card - j :=
  card_sdiff_pairCards N r j hr hj hjN S hS

/-- The unpaired cards of the complement pile: `(univ \ S) \ pairCards` has
`N - m - j` elements. -/
theorem card_freeOut (N m r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N)) (hScard : S.card = m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S))) :
    ((Finset.univ \ S) \ pairCards N r j hr hj hjN).card = N - m - j := by
  have hsplitC : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ Finset.univ \ S) ↔
      (pairB N r j hjN i ∈ Finset.univ \ S)) := split_compl_of_split N r j hr hj hjN S hS
  have hcardC : (Finset.univ \ S).card = N - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
      Fintype.card_fin, hScard]
  rw [card_sdiff_pairCards N r j hr hj hjN (Finset.univ \ S) hsplitC, hcardC]

/-- **Reconstruction recovers the destination (left inverse).**  For a destination
`T` whose pairs are all split in both `S` and `T`, reconstructing from the flip
set `A = {i : pairInSet i ∉ T}` and the unpaired departure/arrival sets gives
back `T`. -/
theorem reconstructPile_eq_of_flipData
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (hTsplit : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T) ↔ (pairB N r j hjN i ∈ T))) :
    reconstructPile N r j hr hj hjN S
      (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T))
      ((S \ T) \ pairCards N r j hr hj hjN)
      ((T \ S) \ pairCards N r j hr hj hjN) = T := by
  let A := Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉ T)
  let BL := (S \ T) \ pairCards N r j hr hj hjN
  let BR := (T \ S) \ pairCards N r j hr hj hjN
  change reconstructPile N r j hr hj hjN S A BL BR = T
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1, (Finset.mem_sdiff.mp hx).2⟩
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN := by
    intro x hx
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2⟩,
        (Finset.mem_sdiff.mp hx).2⟩
  have hL : S \ reconstructPile N r j hr hj hjN S A BL BR = S \ T := by
    rw [reconstructPile_sdiff_left N r j hr hj hjN S hS A BL BR hBLsub hBRsub]
    have hD1 := sdiff_inter_pairCards_eq_image N r j hr hj hjN S T hS hTsplit
    have hdecomp : S \ T = ((S \ T) ∩ pairCards N r j hr hj hjN) ∪ BL := by
      ext x
      by_cases hP : x ∈ pairCards N r j hr hj hjN <;> simp [BL]
    calc A.image (pairInSet N r j hr hj hjN S) ∪ BL
        = ((S \ T) ∩ pairCards N r j hr hj hjN) ∪ BL := by rw [hD1]
      _ = S \ T := hdecomp.symm
  have hR : reconstructPile N r j hr hj hjN S A BL BR \ S = T \ S := by
    rw [reconstructPile_sdiff_right N r j hr hj hjN S hS A BL BR hBLsub hBRsub]
    have hD2 := sdiff_inter_pairCards_eq_image_partner N r j hr hj hjN S T hS hTsplit
    have hdecomp : T \ S = ((T \ S) ∩ pairCards N r j hr hj hjN) ∪ BR := by
      ext x
      by_cases hP : x ∈ pairCards N r j hr hj hjN <;> simp [BR]
    calc A.image (pairPartner N r j hr hj hjN S) ∪ BR
        = ((T \ S) ∩ pairCards N r j hr hj hjN) ∪ BR := by rw [hD2]
      _ = T \ S := hdecomp.symm
  ext x
  constructor
  · intro hx
    by_cases hxS : x ∈ S
    · have hnx : x ∉ S \ reconstructPile N r j hr hj hjN S A BL BR :=
        fun h => (Finset.mem_sdiff.mp h).2 hx
      have hnxT : x ∉ S \ T := fun hST => hnx (hL.symm ▸ hST)
      by_contra hT'
      exact hnxT (Finset.mem_sdiff.mpr ⟨hxS, hT'⟩)
    · have h : x ∈ reconstructPile N r j hr hj hjN S A BL BR \ S :=
        Finset.mem_sdiff.mpr ⟨hx, hxS⟩
      rw [hR] at h
      exact (Finset.mem_sdiff.mp h).1
  · intro hx
    by_cases hxS : x ∈ S
    · have hnxST : x ∉ S \ T := fun h => (Finset.mem_sdiff.mp h).2 hx
      have hnx : x ∉ S \ reconstructPile N r j hr hj hjN S A BL BR :=
        fun h => hnxST (hL ▸ h)
      by_contra h
      exact hnx (Finset.mem_sdiff.mpr ⟨hxS, h⟩)
    · have h : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx, hxS⟩
      rw [← hR] at h
      exact (Finset.mem_sdiff.mp h).1

/-- **Forward map recovers the triple (right inverse).**  Reading the flip set
and the unpaired departure/arrival sets back off a reconstructed pile returns
the original `(A, BL, BR)`. -/
theorem fwd_reconstructPile_eq
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Finset (Fin N))
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S) ↔ (pairB N r j hjN i ∈ S)))
    (a : Nat) (ha : a ≤ k)
    (A : Finset (Fin j)) (hA : A ∈ Finset.powersetCard a Finset.univ)
    (BL : Finset (Fin N))
    (hBL : BL ∈ Finset.powersetCard (k - a) (S \ pairCards N r j hr hj hjN))
    (BR : Finset (Fin N))
    (hBR : BR ∈ Finset.powersetCard (k - a) ((Finset.univ \ S) \ pairCards N r j hr hj hjN)) :
    (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉
        reconstructPile N r j hr hj hjN S A BL BR),
      ((S \ reconstructPile N r j hr hj hjN S A BL BR) \ pairCards N r j hr hj hjN,
       (reconstructPile N r j hr hj hjN S A BL BR \ S) \ pairCards N r j hr hj hjN))
      = (A, (BL, BR)) := by
  have hBLsub : BL ⊆ S \ pairCards N r j hr hj hjN := (Finset.mem_powersetCard.mp hBL).1
  have hBRsub : BR ⊆ (Finset.univ \ S) \ pairCards N r j hr hj hjN :=
    (Finset.mem_powersetCard.mp hBR).1
  -- component 1: the flip set read off the reconstruction is A
  have h1 : Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S i ∉
      reconstructPile N r j hr hj hjN S A BL BR) = A := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hnot
      by_contra hiA
      have hpinS : pairInSet N r j hr hj hjN S i ∈ S :=
        pairInSet_mem_of_split N r j hr hj hjN S i (hS i)
      have hnotImg : pairInSet N r j hr hj hjN S i ∉
          A.image (pairInSet N r j hr hj hjN S) := by
        intro him
        obtain ⟨i', hiA', hi'⟩ := Finset.mem_image.mp him
        have hii : i' = i := pairInSet_injective N r j hr hj hjN S hi'
        rw [hii] at hiA'
        exact hiA hiA'
      have hnotBL : pairInSet N r j hr hj hjN S i ∉ BL := by
        intro hBLi
        have hsb : pairInSet N r j hr hj hjN S i ∈ S \ pairCards N r j hr hj hjN := hBLsub hBLi
        exact (Finset.mem_sdiff.mp hsb).2 (pairInSet_mem_pairCards N r j hr hj hjN S i)
      have hkept : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) :=
        Finset.mem_sdiff.mpr ⟨hpinS, fun h => Or.elim (Finset.mem_union.mp h) hnotImg hnotBL⟩
      exact hnot (Finset.mem_union.mpr (Or.inl hkept))
    · intro hiA
      intro hmem
      have hunion : pairInSet N r j hr hj hjN S i ∈
          S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL) ∨
          pairInSet N r j hr hj hjN S i ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR :=
        Finset.mem_union.mp (show pairInSet N r j hr hj hjN S i ∈
          (S \ (A.image (pairInSet N r j hr hj hjN S) ∪ BL)) ∪
          (A.image (pairPartner N r j hr hj hjN S) ∪ BR) from hmem)
      cases hunion with
      | inl h =>
          exact (Finset.mem_sdiff.mp h).2
            (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, hiA, rfl⟩)))
      | inr h =>
          have hYsub : A.image (pairPartner N r j hr hj hjN S) ∪ BR ⊆ Finset.univ \ S := by
            apply Finset.union_subset
            · exact pairPartner_image_subset_compl N r j hr hj hjN S hS A
            · intro y hy
              exact (Finset.mem_sdiff.mp (hBRsub hy)).1
          exact (Finset.mem_sdiff.mp (hYsub h)).2
            (pairInSet_mem_of_split N r j hr hj hjN S i (hS i))
  -- component 2: the departure set read off is BL
  have h2 : (S \ reconstructPile N r j hr hj hjN S A BL BR) \ pairCards N r j hr hj hjN = BL := by
    rw [reconstructPile_sdiff_left N r j hr hj hjN S hS A BL BR hBLsub hBRsub]
    ext x
    constructor
    · intro hx
      have hx1 : x ∈ A.image (pairInSet N r j hr hj hjN S) ∪ BL := (Finset.mem_sdiff.mp hx).1
      have hxp : x ∉ pairCards N r j hr hj hjN := (Finset.mem_sdiff.mp hx).2
      cases Finset.mem_union.mp hx1 with
      | inl hImg =>
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hImg
          have hpc : pairInSet N r j hr hj hjN S i' ∈ pairCards N r j hr hj hjN :=
            pairInSet_mem_pairCards N r j hr hj hjN S i'
          rw [hi'] at hpc
          exact absurd hpc hxp
      | inr hBL' => exact hBL'
    · intro hxB
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union.mpr (Or.inr hxB), (Finset.mem_sdiff.mp (hBLsub hxB)).2⟩
  -- component 3: the arrival set read off is BR
  have h3 : (reconstructPile N r j hr hj hjN S A BL BR \ S) \ pairCards N r j hr hj hjN = BR := by
    rw [reconstructPile_sdiff_right N r j hr hj hjN S hS A BL BR hBLsub hBRsub]
    ext x
    constructor
    · intro hx
      have hx1 : x ∈ A.image (pairPartner N r j hr hj hjN S) ∪ BR := (Finset.mem_sdiff.mp hx).1
      have hxp : x ∉ pairCards N r j hr hj hjN := (Finset.mem_sdiff.mp hx).2
      cases Finset.mem_union.mp hx1 with
      | inl hImg =>
          obtain ⟨i', _, hi'⟩ := Finset.mem_image.mp hImg
          have hpc : pairPartner N r j hr hj hjN S i' ∈ pairCards N r j hr hj hjN :=
            pairPartner_mem_pairCards N r j hr hj hjN S i'
          rw [hi'] at hpc
          exact absurd hpc hxp
      | inr hBR' => exact hBR'
    · intro hxB
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_union.mpr (Or.inr hxB), (Finset.mem_sdiff.mp (hBRsub hxB)).2⟩
  simp [h1, h2, h3]

/-- **Case-2 fibre count.**  The number of reachable destinations `T` of a
`k`-exchange from `S` in which every pair stays split and exactly `a` pairs flip
is

    C(j, a) · C(m - j, k - a) · C(N - m - j, k - a).

The bijection sends `T` to `(A, BL, BR)` where `A` is the flip set and `BL`,
`BR` are the unpaired departure/arrival sets; the inverse reconstructs the pile.
This is the counting input to the Case-2 eigenvalue formula. -/
theorem card_filter_reachSet_flipCount_eq
    (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S : Membership N m)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S.1) ↔ (pairB N r j hjN i ∈ S.1)))
    (a : Nat) (ha : a ≤ k) :
    ((ReachSet N m k hm hk hkm S).filter
      (fun T => (∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1))) ∧
        flipCount N r j hr hj hjN S.1 T.1 = a)).card =
      Nat.choose j a * Nat.choose (m - j) (k - a) * Nat.choose (N - m - j) (k - a) := by
  have hcardA : ((Finset.univ : Finset (Fin j)).powersetCard a).card = Nat.choose j a := by
    simp [Finset.card_powersetCard]
  have hcardBL : ((S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a)).card =
      Nat.choose (m - j) (k - a) := by
    simp [Finset.card_powersetCard, card_freeS N r j hr hj hjN S.1 hS, S.2]
  have hcardBR : (((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a)).card =
      Nat.choose (N - m - j) (k - a) := by
    simp [Finset.card_powersetCard, card_freeOut N m r j hr hj hjN S.1 S.2 hS]
  have hbij : ((ReachSet N m k hm hk hkm S).filter
      (fun T => (∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1))) ∧
        flipCount N r j hr hj hjN S.1 T.1 = a)).card =
      ((Finset.univ : Finset (Fin j)).powersetCard a ×ˢ
        ((S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) ×ˢ
          ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a))).card := by
    let fwd (T : Membership N m)
        (hT : T ∈ (ReachSet N m k hm hk hkm S).filter
          (fun T => (∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1))) ∧
            flipCount N r j hr hj hjN S.1 T.1 = a)) :
        Finset (Fin j) × (Finset (Fin N) × Finset (Fin N)) :=
      (Finset.univ.filter (fun i : Fin j => pairInSet N r j hr hj hjN S.1 i ∉ T.1),
        ((S.1 \ T.1) \ pairCards N r j hr hj hjN, (T.1 \ S.1) \ pairCards N r j hr hj hjN))
    let inv (p : Finset (Fin j) × (Finset (Fin N) × Finset (Fin N)))
        (hp : p ∈ (Finset.univ : Finset (Fin j)).powersetCard a ×ˢ
          ((S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) ×ˢ
            ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a))) :
        Membership N m :=
      ⟨reconstructPile N r j hr hj hjN S.1 p.1 p.2.1 p.2.2,
        reconstructPile_card N m k hm hk hkm r j hr hj hjN S.1 S.2 hS a ha
          p.1 ((Finset.mem_product.mp hp).1)
          p.2.1 ((Finset.mem_product.mp (Finset.mem_product.mp hp).2).1)
          p.2.2 ((Finset.mem_product.mp (Finset.mem_product.mp hp).2).2)⟩
    refine Finset.card_bij' fwd inv ?_ ?_ ?_ ?_
    · -- hi: forward map lands in the target
      intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rcases hT with ⟨hReach, hsplit, hflip⟩
      simp only [ReachSet, Finset.mem_filter, Finset.mem_univ, true_and] at hReach
      rcases hReach with ⟨hLeave, hEnter⟩
      have hAcard : (Finset.univ.filter (fun i : Fin j =>
          pairInSet N r j hr hj hjN S.1 i ∉ T.1)).card = a := by
        rw [← flipCount_eq_card_pairInSet_filter N r j hr hj hjN S.1 T.1 hS hsplit, hflip]
      simp only [Finset.mem_product]
      constructor
      · rw [Finset.mem_powersetCard]
        exact ⟨fun x _ => Finset.mem_univ x, hAcard⟩
      · constructor
        · rw [Finset.mem_powersetCard]
          constructor
          · intro x hx
            have hx1 : x ∈ S.1 \ T.1 := (Finset.mem_sdiff.mp hx).1
            exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx1).1, (Finset.mem_sdiff.mp hx).2⟩
          · rw [Finset.card_sdiff, Finset.inter_comm,
              sdiff_inter_pairCards_eq_image N r j hr hj hjN S.1 T.1 hS hsplit,
              Finset.card_image_of_injective _ (pairInSet_injective N r j hr hj hjN S.1),
              hAcard, hLeave]
        · rw [Finset.mem_powersetCard]
          constructor
          · intro x hx
            have hx1 : x ∈ T.1 \ S.1 := (Finset.mem_sdiff.mp hx).1
            exact Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx1).2⟩,
                (Finset.mem_sdiff.mp hx).2⟩
          · rw [Finset.card_sdiff, Finset.inter_comm,
              sdiff_inter_pairCards_eq_image_partner N r j hr hj hjN S.1 T.1 hS hsplit,
              Finset.card_image_of_injective _ (pairPartner_injective N r j hr hj hjN S.1),
              hAcard, hEnter]
    · -- hj: inverse map lands in the source
      intro p hp
      have hp1 : p.1 ∈ (Finset.univ : Finset (Fin j)).powersetCard a :=
        (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ (S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) ×ˢ
          ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp).2
      have hp21 : p.2.1 ∈ (S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp2).1
      have hp22 : p.2.2 ∈ ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp2).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · simp only [ReachSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact reconstructPile_reach N m k hm hk hkm r j hr hj hjN S.1 S.2 hS a ha
          p.1 hp1 p.2.1 hp21 p.2.2 hp22
      · constructor
        · exact reconstructPile_split N m k hm hk hkm r j hr hj hjN S.1 S.2 hS a ha
            p.1 hp1 p.2.1 hp21 p.2.2 hp22
        · exact reconstructPile_flipCount N m k hm hk hkm r j hr hj hjN S.1 S.2 hS a ha
            p.1 hp1 p.2.1 hp21 p.2.2 hp22
    · -- left inverse
      intro T hT
      have hsplit : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1)) :=
        (Finset.mem_filter.mp hT).2.1
      dsimp only [fwd, inv]
      refine Subtype.ext ?_
      exact reconstructPile_eq_of_flipData N m k hm hk hkm r j hr hj hjN S.1 T.1 hS hsplit
    · -- right inverse
      intro p hp
      have hp1 : p.1 ∈ (Finset.univ : Finset (Fin j)).powersetCard a :=
        (Finset.mem_product.mp hp).1
      have hp2 : p.2 ∈ (S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) ×ˢ
          ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp).2
      have hp21 : p.2.1 ∈ (S.1 \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp2).1
      have hp22 : p.2.2 ∈ ((Finset.univ \ S.1) \ pairCards N r j hr hj hjN).powersetCard (k - a) :=
        (Finset.mem_product.mp hp2).2
      dsimp only [fwd, inv]
      exact fwd_reconstructPile_eq N m k hm hk hkm r j hr hj hjN S.1 hS a ha
        p.1 hp1 p.2.1 hp21 p.2.2 hp22
  rw [hbij, Finset.card_product, Finset.card_product, hcardA, hcardBL, hcardBR]
  exact (Nat.mul_assoc _ _ _).symm

/-- **Flip-count bound (`a > k` fibres vanish).**  For a reachable destination
`T` of a `k`-exchange from an all-split source `S` in which every pair also
stays split, at most `k` pairs flip.  Each flipping pair contributes its
source-side member `pairInSet S i`, which must leave `S` (lie in `S \ T`), and
`pairInSet` is injective while `|S \ T| = k`.  This makes the `a > k` fibres of
the Case-2 flip-count regrouping empty. -/
theorem flipCount_le_k (N m k : Nat) (hm : m ≤ N) (hk : k ≤ m) (hkm : k ≤ N - m)
    (r j : Nat) (hr : r ≤ N) (hj : j ≤ r) (hjN : r + j ≤ N)
    (S T : Membership N m) (hT : T ∈ ReachSet N m k hm hk hkm S)
    (hS : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ S.1) ↔ (pairB N r j hjN i ∈ S.1)))
    (hTsplit : ∀ i : Fin j, ¬((pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1))) :
    flipCount N r j hr hj hjN S.1 T.1 ≤ k := by
  -- `|S \ T| = k` from the ReachSet membership.
  have hST : (S.1 \ T.1).card = k := ((Finset.mem_filter.mp hT).2).1
  -- The flip set, mapped by `pairInSet S.1`, lands in `S \ T`.
  have hsub : Finset.image (pairInSet N r j hr hj hjN S.1)
      (Finset.univ.filter
        (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1)))) ⊆
      S.1 \ T.1 := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    have hflip : ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1)) :=
      (Finset.mem_filter.mp hi).2
    rw [Finset.mem_sdiff]
    constructor
    · exact pairInSet_mem_of_split N r j hr hj hjN S.1 i (hS i)
    · by_cases hA : pairA N r j hr hj i ∈ S.1
      · have e : pairInSet N r j hr hj hjN S.1 i = pairA N r j hr hj i := by
          simp [pairInSet, hA]
        rw [e]
        intro hAT
        exact hflip (propext (⟨fun _ => hA, fun _ => hAT⟩ :
          (pairA N r j hr hj i ∈ T.1) ↔ (pairA N r j hr hj i ∈ S.1)))
      · have hb : pairB N r j hjN i ∈ S.1 := by
          by_contra hb
          exact hS i (⟨fun h => absurd h hA, fun h => absurd h hb⟩ :
            (pairA N r j hr hj i ∈ S.1) ↔ (pairB N r j hjN i ∈ S.1))
        have e : pairInSet N r j hr hj hjN S.1 i = pairB N r j hjN i := by
          simp [pairInSet, hA]
        rw [e]
        have hAT : pairA N r j hr hj i ∈ T.1 := by
          by_contra hAT
          exact hflip (propext (⟨fun h => absurd h hAT, fun h => absurd h hA⟩ :
            (pairA N r j hr hj i ∈ T.1) ↔ (pairA N r j hr hj i ∈ S.1)))
        intro hBT
        exact hTsplit i (⟨fun _ => hBT, fun _ => hAT⟩ :
          (pairA N r j hr hj i ∈ T.1) ↔ (pairB N r j hjN i ∈ T.1))
  -- `pairInSet S.1` is injective, so the image has the same cardinality.
  have himage : (Finset.image (pairInSet N r j hr hj hjN S.1)
      (Finset.univ.filter
        (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1))))).card =
      (Finset.univ.filter
        (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1)))).card :=
    Finset.card_image_of_injective
      (Finset.univ.filter
        (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1))))
      (pairInSet_injective N r j hr hj hjN S.1)
  calc flipCount N r j hr hj hjN S.1 T.1
      = (Finset.univ.filter
          (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1)))).card := rfl
    _ = (Finset.image (pairInSet N r j hr hj hjN S.1)
          (Finset.univ.filter
            (fun i : Fin j => ¬((pairA N r j hr hj i ∈ T.1) = (pairA N r j hr hj i ∈ S.1))))).card :=
      himage.symm
    _ ≤ (S.1 \ T.1).card := Finset.card_le_card hsub
    _ = k := hST

/-- **Microscopic eigenfunction identity.**  Every signed mode `F_j` of the
selected pairs is an eigenfunction of the subset-exchange kernel with the
Johnson distance-`k` eigenvalue:
`applyFn (subsetExchangeMembershipKernel p) F_j S = blEigenvalue N m k j * F_j S`.
The unsplit-pair case is Case 1; the all-split case sums the kernel over
`ReachSet S`, factors `F_j T = F_j S * (-1)^{flipCount S T}`, regroups by flip
count, counts each fibre by the triple bijection (empty above `k`), and
recognises the sum as `blEigenvalue`. -/
theorem applyFn_signedMode_eq_blEigenvalue_mul
    (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N)
    (S : Membership p.N p.m) :
    applyFn (subsetExchangeMembershipKernel p)
      (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S =
      blEigenvalue p.N p.m p.k j *
        signedMode p.N p.r j p.hrN hj hjN S.1 := by
  by_cases huns : ∃ i : Fin j, (pairA p.N p.r j p.hrN hj i ∈ S.1) ↔
      (pairB p.N p.r j hjN i ∈ S.1)
  · obtain ⟨i, hi⟩ := huns
    rw [applyFn_signedMode_of_unsplit_pair p j hj hjN i S hi,
      (signedMode_eq_zero p.N p.r j p.hrN hj hjN S.1).mpr ⟨i, hi⟩]
    ring
  · have hsplit : ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ S.1) ↔
        (pairB p.N p.r j hjN i ∈ S.1)) := fun i h => huns ⟨i, h⟩
    rw [applyFn_subsetExchange_eq_reachSet_sum]
    -- The summand vanishes at destinations with an unsplit pair.
    have hzero (T : Membership p.N p.m)
        (hT : ¬∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
          (pairB p.N p.r j hjN i ∈ T.1))) :
        signedMode p.N p.r j p.hrN hj hjN T.1 = 0 := by
      rw [signedMode_eq_zero]
      simp only [not_forall] at hT
      obtain ⟨i, hi⟩ := hT
      exact ⟨i, not_not.mp hi⟩
    have hsum : ∑ T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S,
        signedMode p.N p.r j p.hrN hj hjN T.1 =
        ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
          (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
            (pairB p.N p.r j hjN i ∈ T.1))),
          signedMode p.N p.r j p.hrN hj hjN T.1 := by
      calc ∑ T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S,
            signedMode p.N p.r j p.hrN hj hjN T.1
          = ∑ T ∈ ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S,
              (if ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
                (pairB p.N p.r j hjN i ∈ T.1)) then signedMode p.N p.r j p.hrN hj hjN T.1
                else 0) := by
            refine Finset.sum_congr rfl (fun T _ => ?_)
            by_cases hT : ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
              (pairB p.N p.r j hjN i ∈ T.1))
            · simp [hT]
            · simp [hT, hzero T hT]
        _ = ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
            (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
              (pairB p.N p.r j hjN i ∈ T.1))),
            signedMode p.N p.r j p.hrN hj hjN T.1 :=
          (Finset.sum_filter _ _).symm
    rw [hsum]
    -- Factor the signed mode of each all-split destination.
    have hfac : ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
        (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
          (pairB p.N p.r j hjN i ∈ T.1))),
        signedMode p.N p.r j p.hrN hj hjN T.1 =
        signedMode p.N p.r j p.hrN hj hjN S.1 *
          ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
            (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
              (pairB p.N p.r j hjN i ∈ T.1))),
            (-1 : Rat) ^ flipCount p.N p.r j p.hrN hj hjN S.1 T.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T hT => ?_)
      exact signedMode_eq_mul_pow_flipCount p.N p.r j p.hrN hj hjN S.1 T.1 hsplit
        ((Finset.mem_filter.mp hT).2)
    rw [hfac]
    -- Regroup the sign sum by flip count (Membership version of the fiberwise
    -- calc, mirroring `sum_neg_one_pow_flipCount_eq_sum_range_mul_card`).
    have hmaps : ∀ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
        (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
          (pairB p.N p.r j hjN i ∈ T.1))),
        flipCount p.N p.r j p.hrN hj hjN S.1 T.1 ∈ Finset.range (j + 1) :=
      fun T _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (flipCount_le p.N p.r j p.hrN hj hjN S.1 T.1))
    have hregr : ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
        (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
          (pairB p.N p.r j hjN i ∈ T.1))),
        (-1 : Rat) ^ flipCount p.N p.r j p.hrN hj hjN S.1 T.1 =
        ∑ a ∈ Finset.range (j + 1), (-1 : Rat) ^ a *
          (((ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
            (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
              (pairB p.N p.r j hjN i ∈ T.1)))).filter
            (fun T => flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a)).card := by
      calc ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
            (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
              (pairB p.N p.r j hjN i ∈ T.1))),
          (-1 : Rat) ^ flipCount p.N p.r j p.hrN hj hjN S.1 T.1
          = ∑ a ∈ Finset.range (j + 1),
              ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
                (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
                  (pairB p.N p.r j hjN i ∈ T.1))) with
                flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a,
                (-1 : Rat) ^ flipCount p.N p.r j p.hrN hj hjN S.1 T.1 :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
        _ = ∑ a ∈ Finset.range (j + 1),
              ∑ T ∈ (ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
                (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
                  (pairB p.N p.r j hjN i ∈ T.1))) with
                flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a,
                (-1 : Rat) ^ a := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun T hT => ?_))
            rw [(Finset.mem_filter.mp hT).2]
        _ = ∑ a ∈ Finset.range (j + 1),
              (((ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
                (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
                  (pairB p.N p.r j hjN i ∈ T.1)))).filter
                (fun T => flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a)).card *
                (-1 : Rat) ^ a := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = ∑ a ∈ Finset.range (j + 1), (-1 : Rat) ^ a *
              (((ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
                (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
                  (pairB p.N p.r j hjN i ∈ T.1)))).filter
                (fun T => flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a)).card := by
            refine Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    rw [hregr]
    -- Count each flip-count fibre: the triple bijection below `k`, empty above.
    have hcard (a : Nat) :
        (((ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
          (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
            (pairB p.N p.r j hjN i ∈ T.1)))).filter
          (fun T => flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a)).card =
        if a ≤ p.k then
          Nat.choose j a * Nat.choose (p.m - j) (p.k - a) *
            Nat.choose (p.N - p.m - j) (p.k - a)
        else 0 := by
      split
      · rename_i ha
        rw [Finset.filter_filter,
          card_filter_reachSet_flipCount_eq p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm
            p.hknm p.r j p.hrN hj hjN S hsplit a ha]
      · rename_i ha
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro T hT hfeq
        have hTsplit : ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
            (pairB p.N p.r j hjN i ∈ T.1)) :=
          (Finset.mem_filter.mp hT).2
        have hle : flipCount p.N p.r j p.hrN hj hjN S.1 T.1 ≤ p.k :=
          flipCount_le_k p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm p.r j p.hrN hj hjN
            S T (Finset.mem_filter.mp hT).1 hsplit hTsplit
        omega
    -- Recognise the regrouped sum as the eigenvalue numerator.
    have hsum2 : ∑ a ∈ Finset.range (j + 1), (-1 : Rat) ^ a *
        (((ReachSet p.N p.m p.k (Nat.le_of_lt p.hmn) p.hkm p.hknm S).filter
          (fun T => ∀ i : Fin j, ¬((pairA p.N p.r j p.hrN hj i ∈ T.1) ↔
            (pairB p.N p.r j hjN i ∈ T.1)))).filter
          (fun T => flipCount p.N p.r j p.hrN hj hjN S.1 T.1 = a)).card =
        ∑ a ∈ Finset.range (j + 1), blEigenvalueSummand p.N p.m p.k j a := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hcard, blEigenvalueSummand]
      by_cases ha : a ≤ p.k <;> simp [ha] <;> push_cast <;> ring
    rw [hsum2, blEigenvalue, transitionDenominator,
      Nat.cast_mul, div_eq_mul_inv]
    ring

/-- **Iterated exchange / eigenvalue powers.**  Applying the same subset-exchange
kernel `t` times, the signed mode `F_j` contracts by the `t`-th power of its
eigenvalue:
`(applyFn P)^t F_j S = blEigenvalue N m k j ^ t * F_j S`.
Because `F_j` is built from the selected-pair structure only — it does not
depend on the exchange size `k` — the same modes diagonalise the whole fixed
two-pile exchange family simultaneously (each `applyFn P_k` separately, by
`applyFn_signedMode_eq_blEigenvalue_mul`, and their iterates here). -/
theorem applyFn_iter_signedMode
    (p : ExchangeAdmissible) (j : Nat) (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    ∀ t : Nat, ∀ S : Membership p.N p.m,
    (applyFn (subsetExchangeMembershipKernel p))^[t]
      (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S =
      blEigenvalue p.N p.m p.k j ^ t *
        signedMode p.N p.r j p.hrN hj hjN S.1 := by
  intro t
  induction t with
  | zero =>
    intro S
    simp
  | succ t ih =>
    intro S
    rw [Function.iterate_succ_apply']
    have hiter : (applyFn (subsetExchangeMembershipKernel p))^[t]
        (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) =
        fun T => blEigenvalue p.N p.m p.k j ^ t *
          signedMode p.N p.r j p.hrN hj hjN T.1 := by
      funext T
      exact ih T
    rw [hiter]
    -- Pull the constant factor out of the row expectation.
    have hlin : applyFn (subsetExchangeMembershipKernel p)
        (fun T => blEigenvalue p.N p.m p.k j ^ t *
          signedMode p.N p.r j p.hrN hj hjN T.1) S =
        blEigenvalue p.N p.m p.k j ^ t *
          applyFn (subsetExchangeMembershipKernel p)
            (fun T => signedMode p.N p.r j p.hrN hj hjN T.1) S := by
      simp only [applyFn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun T _ => by ring)
    rw [hlin, applyFn_signedMode_eq_blEigenvalue_mul p j hj hjN S]
    rw [pow_succ]
    ring

end FiniteDeck
end Shufflemath