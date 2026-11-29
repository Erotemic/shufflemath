module

public import Shufflemath.GSR
public import Shufflemath.FiberLifting
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiberDisintegration

/-!
# Exact finite disintegration of the uniform law

For any surjection `observe : β → α` of nonempty finite types, define:

* `fiberLaw x`: the uniform law among microscopic states observed as `x`;
* `marginalLaw`: the probability of `x` under the uniform law on `β`.

Both are defined by exact rational weights and fiber cardinalities, not by
sampling or enumerating permutations. The main theorem reconstructs the
uniform microscopic law from this marginal and these conditionals. It does
*not* require equal-size fibers.

The Commander specialization only needs to identify `marginalLaw` with the
existing hypergeometric `commanderStationary`. That is a single explicit
fiber-counting theorem, rather than an unstructured equality of enormous
probability distributions.
-/

variable {α β : Type*}
variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable [Nonempty β]

/-- All microscopic states with observation `x`. -/
def fiberSet (observe : β → α) (x : α) : Finset β :=
  Finset.univ.filter (fun b => observe b = x)

/-- Every fiber of a surjection has positive cardinality. -/
theorem fiber_card_pos (observe : β → α)
    (hsurj : Function.Surjective observe) (x : α) :
    0 < (fiberSet observe x).card := by
  apply Finset.card_pos.mpr
  obtain ⟨b, hb⟩ := hsurj x
  exact ⟨b, by simp [fiberSet, hb]⟩

omit [Fintype β] [DecidableEq β] [Nonempty β] in
theorem sum_if_constant (s : Finset β) (p : β → Prop)
    [DecidablePred p] (c : Rat) :
    (∑ b ∈ s, if p b then c else 0) = ((s.filter p).card : Rat) * c := by
  classical
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

/-- Finite fibers partition the complete microscopic state space. The
proof is a Fubini rearrangement, not a computation of `Fintype.card β`. -/
theorem sum_fiber_card (observe : β → α) :
    (∑ x : α, ((fiberSet observe x).card : Rat)) =
      (Fintype.card β : Rat) := by
  classical
  calc
    (∑ x : α, ((fiberSet observe x).card : Rat)) =
        ∑ x : α, ∑ b : β, if observe b = x then (1 : Rat) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          simpa only [fiberSet, mul_one] using
            (sum_if_constant (Finset.univ : Finset β)
              (fun b => observe b = x) (1 : Rat)).symm
    _ = ∑ b : β, ∑ x : α, if observe b = x then (1 : Rat) else 0 :=
          Finset.sum_comm
    _ = (Fintype.card β : Rat) := by simp

/-- Exact observed marginal of the uniform microscopic law, expressed in
terms of the cardinality of each fiber. -/
noncomputable def marginalLaw (observe : β → α) : Dist α :=
  Dist.ofFun
    (fun x => ((fiberSet observe x).card : Rat) / (Fintype.card β : Rat))
    (by intro x; positivity)
    (by
      have hden : (Fintype.card β : Rat) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero : Fintype.card β ≠ 0)
      calc
        (∑ x : α, ((fiberSet observe x).card : Rat) / (Fintype.card β : Rat)) =
          (∑ x : α, ((fiberSet observe x).card : Rat)) /
            (Fintype.card β : Rat) := by rw [Finset.sum_div]
        _ = 1 := by rw [sum_fiber_card]; exact div_self hden)

@[simp]
theorem marginalLaw_mass (observe : β → α) (x : α) :
    Dist.mass (marginalLaw observe) x =
      ((fiberSet observe x).card : Rat) / (Fintype.card β : Rat) := by
  simp [marginalLaw]

/-- Uniform conditional law on the fiber of the observed state `x`.
The positive denominator follows from surjectivity. -/
noncomputable def fiberLaw (observe : β → α)
    (hsurj : Function.Surjective observe) : FiniteKernel α β :=
  fun x => Dist.ofFun
    (fun b => if observe b = x then ((fiberSet observe x).card : Rat)⁻¹ else 0)
    (by intro b; split_ifs <;> positivity)
    (by
      have hnonzero : ((fiberSet observe x).card : Rat) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (fiber_card_pos observe hsurj x))
      calc
        (∑ b : β, if observe b = x then
            ((fiberSet observe x).card : Rat)⁻¹ else 0) =
          ((fiberSet observe x).card : Rat) *
            ((fiberSet observe x).card : Rat)⁻¹ := by
              simpa only [fiberSet] using
                (sum_if_constant (Finset.univ : Finset β)
                  (fun b => observe b = x)
                  (((fiberSet observe x).card : Rat)⁻¹))
        _ = 1 := mul_inv_cancel₀ hnonzero)

@[simp]
theorem fiberLaw_mass (observe : β → α)
    (hsurj : Function.Surjective observe) (x : α) (b : β) :
    Dist.mass (fiberLaw observe hsurj x) b =
      (if observe b = x then ((fiberSet observe x).card : Rat)⁻¹ else 0) := by
  simp [fiberLaw]

/-- Unlike an arbitrary stochastic refinement, this explicitly uniform
conditional law is a left inverse to deterministic observation. -/
theorem fiberLaw_recovers (observe : β → α)
    (hsurj : Function.Surjective observe) :
    FiniteKernel.comp (fiberLaw observe hsurj)
      (FiniteKernel.deterministic observe) = FiniteKernel.identity := by
  classical
  funext x
  ext y
  change Dist.mass
      (FiniteKernel.apply (fiberLaw observe hsurj x)
        (FiniteKernel.deterministic observe)) y =
    Dist.mass (Dist.pointMass x) y
  rw [FiniteKernel.apply_mass, Dist.mass_pointMass]
  by_cases hxy : y = x
  · subst y
    have hterm (b : β) :
        Dist.mass (fiberLaw observe hsurj x) b *
          Dist.mass (FiniteKernel.deterministic observe b) x =
        Dist.mass (fiberLaw observe hsurj x) b := by
      simp only [fiberLaw_mass, FiniteKernel.deterministic, Dist.mass_pointMass]
      by_cases hb : observe b = x <;> simp [hb]
    have hsum :
        (∑ b : β, Dist.mass (fiberLaw observe hsurj x) b *
          Dist.mass (FiniteKernel.deterministic observe b) x) =
        (∑ b : β, Dist.mass (fiberLaw observe hsurj x) b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact hterm b
    rw [hsum]
    simpa using (Dist.sum_mass (fiberLaw observe hsurj x))
  · have hzero (b : β) :
        Dist.mass (fiberLaw observe hsurj x) b *
          Dist.mass (FiniteKernel.deterministic observe b) y = 0 := by
        by_cases hb : observe b = x
        · -- The deterministic observation cannot assign mass to a
          -- different macrostate; avoid unfolding the fiber weights.
          have hyb : y ≠ observe b := by simpa only [hb] using hxy
          have hdet : Dist.mass (FiniteKernel.deterministic observe b) y = 0 := by
            change Dist.mass (Dist.pointMass (observe b)) y = 0
            rw [Dist.mass_pointMass]
            simp [hyb]
          rw [hdet, mul_zero]
        · rw [fiberLaw_mass]
          simp [hb]
    have hsumzero :
        (∑ b : β, Dist.mass (fiberLaw observe hsurj x) b *
          Dist.mass (FiniteKernel.deterministic observe b) y) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      exact hzero b
    rw [hsumzero]
    simp [hxy]

omit [DecidableEq β] in
theorem uniform_mass (b : β) :
    Dist.mass (GSR.uniformDist β) b = (Fintype.card β : Rat)⁻¹ := by
  simp [GSR.uniformDist]

/-- Main disintegration theorem: mixing the conditional uniform fiber laws
with their (possibly very unequal) relative fiber sizes is *exactly* the
uniform distribution on the complete microscopic state space. -/
theorem marginal_comp_fiber_eq_uniform (observe : β → α)
    (hsurj : Function.Surjective observe) :
    FiniteKernel.apply (marginalLaw observe) (fiberLaw observe hsurj) =
      GSR.uniformDist β := by
  classical
  ext b
  change Dist.mass
      (FiniteKernel.apply (marginalLaw observe) (fiberLaw observe hsurj)) b =
    Dist.mass (GSR.uniformDist β) b
  rw [FiniteKernel.apply_mass, uniform_mass]
  simp only [marginalLaw_mass, fiberLaw_mass]
  have hc : ((fiberSet observe (observe b)).card : Rat) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (fiber_card_pos observe hsurj (observe b)))
  calc
    (∑ x : α, ((fiberSet observe x).card : Rat) / (Fintype.card β : Rat) *
        (if observe b = x then ((fiberSet observe x).card : Rat)⁻¹ else 0)) =
      ((fiberSet observe (observe b)).card : Rat) / (Fintype.card β : Rat) *
        ((fiberSet observe (observe b)).card : Rat)⁻¹ := by
          rw [Finset.sum_eq_single (observe b)]
          · simp
          · intro x _ hx
            simp [Ne.symm hx]
          · simp
    _ = (Fintype.card β : Rat)⁻¹ := by
      rw [div_eq_mul_inv]
      calc
        ((fiberSet observe (observe b)).card : Rat) *
            (Fintype.card β : Rat)⁻¹ *
            ((fiberSet observe (observe b)).card : Rat)⁻¹ =
          (Fintype.card β : Rat)⁻¹ *
            (((fiberSet observe (observe b)).card : Rat) *
              ((fiberSet observe (observe b)).card : Rat)⁻¹) := by ring
        _ = (Fintype.card β : Rat)⁻¹ := by rw [mul_inv_cancel₀ hc, mul_one]

/-- A stationary macro law has uniform microscopic disintegration whenever
its point masses agree with the explicit relative fiber cardinalities.
The only remaining obligation for a concrete shuffle is thus a counting
identity, not a 99!-state kernel calculation. -/
theorem stationary_disintegrates_of_mass
    (observe : β → α) (hsurj : Function.Surjective observe)
    (stationary : Dist α)
    (hweights : ∀ x, Dist.mass stationary x =
      ((fiberSet observe x).card : Rat) / (Fintype.card β : Rat)) :
    FiniteKernel.apply stationary (fiberLaw observe hsurj) =
      GSR.uniformDist β := by
  have hstationary : stationary = marginalLaw observe := by
    ext x
    change Dist.mass stationary x = Dist.mass (marginalLaw observe) x
    rw [marginalLaw_mass]
    exact hweights x
  rw [hstationary]
  exact marginal_comp_fiber_eq_uniform observe hsurj

/-! ### Abstract TV lift isometry (L2a) -/

/-- The named observation-form stochastic-lift TV isometry: for a stochastic
lift `L` with an exact deterministic readout `obs` (`comp L (deterministic obs)
= identity`), applying the same lift to two coarse distributions preserves
their total variation exactly.

This is the observation-style corollary of `FiberLifting.tv_apply_eq_of_leftInverse`
(the general left-inverse form, already in the library).  Originally the
`dev/inkling-hints/2026-11-28-literature/TVLiftSeeds.lean` `tv_lift_isometry_seed`. -/
theorem tv_lift_isometry (L : FiniteKernel α β) (obs : β → α)
    (hrec : FiniteKernel.comp L (FiniteKernel.deterministic obs) =
      FiniteKernel.identity) (μ ν : Dist α) :
    Dist.tv (FiniteKernel.apply μ L) (FiniteKernel.apply ν L) = Dist.tv μ ν :=
  FiberLifting.tv_apply_eq_of_leftInverse L
    (FiniteKernel.deterministic obs) hrec μ ν

/-- **Fiber-lift TV isometry** (L2a): the uniform-fiber lift preserves the
TV of coarse distributions exactly.  The deterministic readout is the
observation itself; its exactness is `fiberLaw_recovers`. -/
theorem tv_fiber_lift (obs : β → α)
    (hs : Function.Surjective obs) (μ ν : Dist α) :
    Dist.tv (FiniteKernel.apply μ (fiberLaw obs hs))
      (FiniteKernel.apply ν (fiberLaw obs hs)) = Dist.tv μ ν :=
  tv_lift_isometry (fiberLaw obs hs) obs (fiberLaw_recovers obs hs) μ ν

/-- **Fiber-lift vs the uniform target**: the TV of the lifted coarse law
to the full uniform target is exactly the TV of the coarse law to the
marginal.  Via `marginal_comp_fiber_eq_uniform` (the lifted marginal is the
full uniform law) and the fiber-lift isometry. -/
theorem tv_fiber_uniform (obs : β → α)
    (hs : Function.Surjective obs) (μ : Dist α) :
    Dist.tv (FiniteKernel.apply μ (fiberLaw obs hs)) (GSR.uniformDist β) =
      Dist.tv μ (marginalLaw obs) := by
  rw [← marginal_comp_fiber_eq_uniform obs hs]
  exact tv_fiber_lift obs hs μ (marginalLaw obs)

/-- **Generic uniform pushforward count**: the mass at `y` of the pushforward
of the uniform law under `f` is the `y`-fiber card fraction.  Reused for
label and cut fibers. -/
theorem mapUniformFiberMass [Nonempty α] (f : α → β) (y : β) :
    Dist.mass ((GSR.uniformDist α).map f) y =
      (Fintype.card {x : α // f x = y} : Rat) / (Fintype.card α : Rat) := by
  classical
  rw [Dist.map_mass_eq_univ_fiber]
  simp only [GSR.mass_uniformDist]
  rw [sum_if_constant]
  simp only [Fintype.card_subtype, div_eq_mul_inv]

/-- **A normalized mass constant on one fiber is the uniform conditional.**
If `dist.mass μ y` is `c` when `obs y = x` and `0` otherwise, then `μ` is the
uniform fiber law over `x`. -/
theorem constant_fiber_mass (obs : β → α)
    (hs : Function.Surjective obs) (x : α) (μ : Dist β) (c : Rat)
    (hm : ∀ y, Dist.mass μ y = if obs y = x then c else 0) :
    μ = fiberLaw obs hs x := by
  classical
  have hsum := Dist.sum_mass μ
  rw [Finset.sum_congr rfl (fun y _ => hm y), sum_if_constant] at hsum
  have hmul : ((fiberSet obs x).card : Rat) * c = 1 := by
    simpa only [fiberSet] using hsum
  have hne : ((fiberSet obs x).card : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (fiber_card_pos obs hs x)
  have hc : c = ((fiberSet obs x).card : Rat)⁻¹ := by
    calc
      c = ((fiberSet obs x).card : Rat)⁻¹ * (((fiberSet obs x).card : Rat) * c) := by
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = ((fiberSet obs x).card : Rat)⁻¹ := by rw [hmul, mul_one]
  ext y
  change Dist.mass μ y = Dist.mass (fiberLaw obs hs x) y
  rw [hm, hc, fiberLaw_mass]

/-- **Fiber-lift TV invariance**: pushing any observation-space law through
the fiber-uniform law yields a state law at total variation exactly the
marginal (membership) TV from the uniform state law.  Fibers carry equal
weights, so the fiber factor cancels pointwise in the overlap sum: the full
state-space TV equals the membership (marginal) TV. -/
theorem fiberLaw_apply_tv_eq_marginal_tv (observe : β → α)
    (hsurj : Function.Surjective observe) (mu : Dist α) :
    Dist.tv (FiniteKernel.apply mu (fiberLaw observe hsurj))
        (GSR.uniformDist β) =
      Dist.tv mu (marginalLaw observe) := by
  classical
  have hfiberpos : ∀ A : α, 0 < (fiberSet observe A).card :=
    fun A => fiber_card_pos observe hsurj A
  have hmass : ∀ b : β, Dist.mass (FiniteKernel.apply mu (fiberLaw observe hsurj)) b =
      Dist.mass mu (observe b) * ((fiberSet observe (observe b)).card : Rat)⁻¹ := by
    intro b
    rw [FiniteKernel.apply_mass, Finset.sum_eq_single (observe b)]
    · rw [fiberLaw_mass]
      simp
    · intro x _ hx
      rw [fiberLaw_mass]
      by_cases h : observe b = x
      · exact (hx h.symm).elim
      · rw [ite_eq_right h]
        simp
    · intro hTA
      exact (hTA (Finset.mem_univ _)).elim
  rw [Dist.tv_eq_one_sub_overlap, Dist.tv_eq_one_sub_overlap]
  rw [← Finset.sum_fiberwise (Finset.univ : Finset β) observe]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  -- inner fiber sum: the summand is constant on the fiber
  have hfiberSum : (∑ b ∈ fiberSet observe A,
        min (Dist.mass (FiniteKernel.apply mu (fiberLaw observe hsurj)) b)
          (Dist.mass (GSR.uniformDist β) b)) =
      (fiberSet observe A).card *
        min (Dist.mass mu A * ((fiberSet observe A).card : Rat)⁻¹)
          (Fintype.card β : Rat)⁻¹ := by
    have hterm : ∀ b ∈ fiberSet observe A,
        min (Dist.mass (FiniteKernel.apply mu (fiberLaw observe hsurj)) b)
            (Dist.mass (GSR.uniformDist β) b) =
          min (Dist.mass mu A * ((fiberSet observe A).card : Rat)⁻¹)
            (Fintype.card β : Rat)⁻¹ := by
      intro b hb
      have hbA : observe b = A := (Finset.mem_filter.mp hb).2
      rw [hmass b, uniform_mass]
      rw [hbA]
    rw [Finset.sum_congr rfl (fun b hb => hterm b hb), Finset.sum_const, nsmul_eq_mul]
  show (∑ b ∈ fiberSet observe A, min (Dist.mass (FiniteKernel.apply mu (fiberLaw observe hsurj)) b)
      (Dist.mass (GSR.uniformDist β) b)) =
    min (Dist.mass mu A) ((marginalLaw observe).mass A)
  rw [hfiberSum]
  have hfcA : (0 : Rat) ≤ ((fiberSet observe A).card : Rat) := by
    exact_mod_cast Nat.cast_nonneg _
  rw [mul_comm ((fiberSet observe A).card : Rat) _, min_mul_of_nonneg _ _ hfcA]
  have hneA : ((fiberSet observe A).card : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (hfiberpos A)
  rw [marginalLaw_mass]
  have key : (Dist.mass mu A * ((fiberSet observe A).card : Rat)⁻¹) *
      ((fiberSet observe A).card : Rat) = Dist.mass mu A := by
    rw [mul_assoc, inv_mul_cancel₀ hneA, mul_one]
  rw [key]
  congr 1
  rw [div_eq_mul_inv, mul_comm ((Fintype.card β : Rat)⁻¹)]

/-- **State-dependent fiber-lift TV invariance**: the same identity as
`fiberLaw_apply_tv_eq_marginal_tv`, but for the kernel that applies the
destination-fiber law at the *current state's* observation — `fun z =>
fiberLaw observe hsurj (observe z)`.  This is the lift used by multi-round
protocols (the final reset reads the fiber of the state at each round, not a
fixed allocation), so the marginal/membership TV is exactly preserved. -/
theorem stateFiberLaw_tv_eq_marginal_tv (observe : β → α)
    (hsurj : Function.Surjective observe) (ν : Dist β) :
    Dist.tv (FiniteKernel.apply ν (fun z => fiberLaw observe hsurj (observe z)))
        (GSR.uniformDist β) =
      Dist.tv (ν.map observe) (marginalLaw observe) := by
  classical
  have hfiberpos : ∀ A : α, 0 < (fiberSet observe A).card :=
    fun A => fiber_card_pos observe hsurj A
  have hmass : ∀ b : β, Dist.mass (FiniteKernel.apply ν (fun z => fiberLaw observe hsurj (observe z))) b =
      (∑ j : β, (if observe j = observe b then Dist.mass ν j else 0)) * ((fiberSet observe (observe b)).card : Rat)⁻¹ := by
    intro b
    rw [FiniteKernel.apply_mass]
    have keyj : ∀ j : β, Dist.mass ν j * Dist.mass (fiberLaw observe hsurj (observe j)) b =
        (if observe j = observe b then Dist.mass ν j else 0) * ((fiberSet observe (observe b)).card : Rat)⁻¹ := by
      intro j
      rw [fiberLaw_mass]
      by_cases h : observe j = observe b
      · rw [ite_eq_left h.symm, ite_eq_left h, ← h]
      · rw [ite_eq_right (fun hb => h hb.symm), ite_eq_right h]
        simp
    rw [show (∑ j : β, Dist.mass ν j * Dist.mass (fiberLaw observe hsurj (observe j)) b) =
        ∑ j : β, (if observe j = observe b then Dist.mass ν j else 0) * ((fiberSet observe (observe b)).card : Rat)⁻¹ from
      Finset.sum_congr rfl (fun j _ => keyj j)]
    rw [Finset.sum_mul]
  have hmap : ∀ A : α, Dist.mass (ν.map observe) A = ∑ j : β, (if observe j = A then Dist.mass ν j else 0) := by
    intro A
    exact Dist.map_mass_eq_univ_fiber ν observe A
  rw [Dist.tv_eq_one_sub_overlap, Dist.tv_eq_one_sub_overlap]
  have hset : (∑ b : β, min (Dist.mass (FiniteKernel.apply ν (fun z => fiberLaw observe hsurj (observe z))) b)
      (Dist.mass (GSR.uniformDist β) b)) =
      ∑ A : α, min (Dist.mass (ν.map observe) A) (Dist.mass (marginalLaw observe) A) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset β) observe]
    apply Finset.sum_congr rfl
    intro A _
    have hfiberSum : (∑ b ∈ fiberSet observe A,
          min (Dist.mass (FiniteKernel.apply ν (fun z => fiberLaw observe hsurj (observe z))) b)
            (Dist.mass (GSR.uniformDist β) b)) =
        min (Dist.mass (ν.map observe) A) (Dist.mass (marginalLaw observe) A) := by
      have hcard : ∀ b ∈ fiberSet observe A,
          min (Dist.mass (FiniteKernel.apply ν (fun z => fiberLaw observe hsurj (observe z))) b)
            (Dist.mass (GSR.uniformDist β) b) =
          min (Dist.mass (ν.map observe) A * ((fiberSet observe A).card : Rat)⁻¹) (Fintype.card β : Rat)⁻¹ := by
        intro b hb
        have hbA : observe b = A := (Finset.mem_filter.mp hb).2
        rw [hmass b, hbA, ← hmap, uniform_mass]
      rw [Finset.sum_congr rfl (fun b hb => hcard b hb), Finset.sum_const, nsmul_eq_mul]
      have hfcA : (0 : Rat) ≤ ((fiberSet observe A).card : Rat) := by exact_mod_cast Nat.cast_nonneg _
      rw [mul_comm ((fiberSet observe A).card : Rat) _, min_mul_of_nonneg _ _ hfcA]
      have hneA : ((fiberSet observe A).card : Rat) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hfiberpos A)
      have key : (Dist.mass (ν.map observe) A * ((fiberSet observe A).card : Rat)⁻¹) *
          ((fiberSet observe A).card : Rat) = Dist.mass (ν.map observe) A := by
        rw [mul_assoc, inv_mul_cancel₀ hneA, mul_one]
      rw [key, marginalLaw_mass, div_eq_mul_inv]
      rw [mul_comm ((Fintype.card β : Rat)⁻¹)]
    exact hfiberSum
  rw [hset]

end FiberDisintegration
end Shufflemath
end
