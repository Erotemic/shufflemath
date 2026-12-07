/-
Markov-chain theory for finite kernels: stationarity, detailed balance,
and self-adjointness of the row operator in the stationary-weighted form.

Abstract theory only — no concrete chain (the Commander chain lives in
`BernoulliLaplace.lean`; the general Bernoulli–Laplace theory lives in
`BernoulliLaplaceGeneral.lean`). Everything is exact rational arithmetic
over finite types.
-/
module

public import Shufflemath.Finite
public import Shufflemath.TotalVariation
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath

variable {alpha : Type*} {beta : Type*}

/-- A distribution `mu` is stationary for the kernel `K` if one
application of `K` leaves it fixed. -/
abbrev Stationary (mu : Dist alpha) (K : FiniteKernel alpha alpha) :=
    FiniteKernel.apply mu K = mu

/-- Stationarity is preserved under iteration: if `mu` is fixed by one
application of `K`, it is fixed by any number of them. Downstream this
lets a stationary certificate be checked once, at the one-step level. -/
theorem stationary_run (n : Nat) (mu : Dist alpha) (K : FiniteKernel alpha alpha)
    (h : Stationary mu K) :
    FiniteKernel.run K n mu = mu := by
  induction n with
  | zero =>
    show FiniteKernel.run K 0 mu = mu
    rfl
  | succ n ih =>
    rw [FiniteKernel.run_succ, ih]
    exact h

/-- Detailed balance (reversibility): the one-step flow of the
stationary measure from `x` to `y` equals the flow from `y` to `x`. -/
abbrev DetailedBalance (mu : Dist alpha) (K : FiniteKernel alpha alpha) :=
    forall x y, Dist.mass mu x * Dist.mass (K x) y =
      Dist.mass mu y * Dist.mass (K y) x

/-- Detailed balance implies stationarity. Summing the balance equation
over `x` at a fixed `y` and using only that the `y`-row of `K` has total
mass `1` gives `mass (apply mu K) y = mass mu y` for every `y` (no
double-sum swap is needed: the swapped index is the one being summed). -/
theorem detailedBalance_implies_stationary
    [Fintype alpha] [DecidableEq alpha]
    (mu : Dist alpha) (K : FiniteKernel alpha alpha)
    (hdb : DetailedBalance mu K) (y : alpha) :
    Dist.mass (FiniteKernel.apply mu K) y = Dist.mass mu y := by
  have h0 : Dist.mass (FiniteKernel.apply mu K) y =
      Finset.sum (Finset.univ : Finset alpha)
        (fun x => Dist.mass mu x * Dist.mass (K x) y) :=
    FiniteKernel.apply_mass mu K y
  rw [h0]
  rw [Finset.sum_congr rfl fun x _ => hdb x y]
  rw [(Finset.mul_sum (Finset.univ : Finset alpha)
      (fun x => Dist.mass (K y) x) (Dist.mass mu y)).symm]
  rw [Dist.sum_mass]
  rw [mul_one]

/-- The row action of the kernel `K` on a function: at `x`, the `K x`
-weighted average of `f`. This is the adjoint-side companion of
`FiniteKernel.apply` (which acts on distributions). -/
def applyFn [Fintype alpha] [Fintype beta] (K : FiniteKernel alpha beta)
    (f : beta → Rat) (x : alpha) : Rat :=
  Finset.sum (Finset.univ : Finset beta) (fun y => Dist.mass (K x) y * f y)

/-- **Functoriality of the row action** (strategy guide §2.1): applying the
composition `K ⊳ L` (first `K`, then `L`) to `f` is the same as applying `L`
and then `K`:
`applyFn (comp K L) f = applyFn K (applyFn L f)`.
This is the function-side companion of `FiniteKernel.comp`; it is the
transport step that lifts the microscopic subset-exchange eigenfunctions
through the count-fiber lift to the macro Bernoulli--Laplace chain. -/
theorem applyFn_comp [Fintype alpha] [Fintype beta] [Fintype gamma]
    [DecidableEq beta] [DecidableEq gamma]
    (K : FiniteKernel alpha beta) (L : FiniteKernel beta gamma) (f : gamma → Rat) :
    applyFn (FiniteKernel.comp K L) f = applyFn K (applyFn L f) := by
  funext x
  have hrow (z : gamma) : Dist.mass (FiniteKernel.comp K L x) z =
      ∑ y : beta, Dist.mass (K x) y * Dist.mass (L y) z := by
    show Dist.mass (FiniteKernel.apply (K x) L) z = _
    exact FiniteKernel.apply_mass (K x) L z
  calc applyFn (FiniteKernel.comp K L) f x
      = ∑ z : gamma, (∑ y : beta, Dist.mass (K x) y * Dist.mass (L y) z) * f z := by
        simp only [applyFn]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [hrow z]
      _ = ∑ z : gamma, ∑ y : beta, Dist.mass (K x) y * Dist.mass (L y) z * f z := by
        refine Finset.sum_congr rfl (fun z _ => ?_)
        rw [mul_comm (∑ y : beta, Dist.mass (K x) y * Dist.mass (L y) z) (f z),
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun y _ => mul_comm _ _)
      _ = ∑ y : beta, ∑ z : gamma, Dist.mass (K x) y * Dist.mass (L y) z * f z :=
        Finset.sum_comm
      _ = ∑ y : beta, Dist.mass (K x) y * ∑ z : gamma, Dist.mass (L y) z * f z := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hre : ∑ z : gamma, Dist.mass (K x) y * Dist.mass (L y) z * f z =
            ∑ z : gamma, Dist.mass (K x) y * (Dist.mass (L y) z * f z) :=
          Finset.sum_congr rfl (fun z _ => by ring)
        rw [hre, ← Finset.mul_sum]
      _ = applyFn K (applyFn L f) x := by
        simp only [applyFn]

/-- **Scalar extraction for the row action**: a constant factor passes through
the `K`-expectation. -/
theorem applyFn_mul_left [Fintype alpha] [Fintype beta]
    (K : FiniteKernel alpha beta) (c : Rat) (f : beta → Rat) :
    applyFn K (fun y => c * f y) = fun x => c * applyFn K f x := by
  funext x
  simp only [applyFn]
  show ∑ y : beta, Dist.mass (K x) y * (c * f y) =
    c * ∑ y : beta, Dist.mass (K x) y * f y
  have hre : ∑ y : beta, Dist.mass (K x) y * (c * f y) =
      ∑ y : beta, c * (Dist.mass (K x) y * f y) :=
    Finset.sum_congr rfl (fun y _ => by ring)
  rw [hre, ← Finset.mul_sum]

/-- **Scalar extraction, `•` form**: the row action is linear in the function
argument. -/
theorem applyFn_smul [Fintype alpha] [Fintype beta]
    (K : FiniteKernel alpha beta) (c : Rat) (f : beta → Rat) :
    applyFn K (c • f) = c • applyFn K f := by
  have h1 : c • f = fun y => c * f y := by funext y; rfl
  have h2 : c • applyFn K f = fun x => c * applyFn K f x := by funext x; rfl
  rw [h1, h2, applyFn_mul_left]

/-- Bilinear form on functions weighted by the distribution `mu`:
`∑ x, mu x * f x * g x`. It is degenerate at states with `mu x = 0`,
so it is not an inner product in the strict sense (over `R`, on the
support of `mu`, it is positive-semidefinite). The name follows the
looser Markov-chain usage. -/
def weightedInner [Fintype alpha] (mu : Dist alpha) (f g : alpha → Rat) : Rat :=
  Finset.sum (Finset.univ : Finset alpha) (fun x => Dist.mass mu x * f x * g x)

/-- Under detailed balance, the row action of the kernel is
self-adjoint in the `mu`-weighted bilinear form:
`weightedInner mu f (K.applyFn g) = weightedInner mu g (K.applyFn f)`. This is the finite, exact
form of reversibility ⇒ self-adjointness. Note the algebraic scope: the
coefficients live in `Rat`, the weighted form is degenerate at points
with `mu x = 0`, and a rational self-adjoint operator need not be
diagonalizable over `Q` — the real spectral statement (orthogonal
eigenbasis in the stationary-weighted form) requires moving to `R` and
handling support/positivity, which is out of scope for this file. -/
theorem selfAdjoint_of_detailedBalance
    [Fintype alpha]
    (mu : Dist alpha) (K : FiniteKernel alpha alpha)
    (hdb : DetailedBalance mu K) (f g : alpha → Rat) :
    weightedInner mu f (applyFn K g) = weightedInner mu g (applyFn K f) := by
  -- Expand the left-hand weighted form to a double sum.
  have hL : weightedInner mu f (applyFn K g) =
      Finset.sum (Finset.univ : Finset alpha)
        (fun x => Finset.sum (Finset.univ : Finset alpha)
          (fun y => (Dist.mass mu x * f x) * (Dist.mass (K x) y * g y))) := by
    rw [weightedInner]
    simp only [applyFn]
    rw [Finset.sum_congr rfl fun x _ =>
        Finset.mul_sum (Finset.univ : Finset alpha)
          (fun y => Dist.mass (K x) y * g y) (Dist.mass mu x * f x)]
  -- Expand the right-hand one the same way (index order y, x).
  have hR : weightedInner mu g (applyFn K f) =
      Finset.sum (Finset.univ : Finset alpha)
        (fun y => Finset.sum (Finset.univ : Finset alpha)
          (fun x => (Dist.mass mu y * g y) * (Dist.mass (K y) x * f x))) := by
    rw [weightedInner]
    simp only [applyFn]
    rw [Finset.sum_congr rfl fun y _ =>
        Finset.mul_sum (Finset.univ : Finset alpha)
          (fun x => Dist.mass (K y) x * f x) (Dist.mass mu y * g y)]
  -- Swap the detailed-balance factors in the double sum.
  have hSwap : Finset.sum (Finset.univ : Finset alpha)
      (fun x => Finset.sum (Finset.univ : Finset alpha)
        (fun y => (Dist.mass mu x * f x) * (Dist.mass (K x) y * g y))) =
      Finset.sum (Finset.univ : Finset alpha)
        (fun x => Finset.sum (Finset.univ : Finset alpha)
          (fun y => (Dist.mass mu y * Dist.mass (K y) x) * (f x * g y))) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = (Dist.mass mu x * Dist.mass (K x) y) * f x * g y := by ring
      _ = (Dist.mass mu y * Dist.mass (K y) x) * f x * g y := by
        rw [hdb x y]
      _ = (Dist.mass mu y * Dist.mass (K y) x) * (f x * g y) := by ring
  -- Pull the y-factor out of the x-sum: Fubini in the reverse direction.
  have hPull : Finset.sum (Finset.univ : Finset alpha)
      (fun x => Finset.sum (Finset.univ : Finset alpha)
        (fun y => (Dist.mass mu y * Dist.mass (K y) x) * (f x * g y))) =
      Finset.sum (Finset.univ : Finset alpha)
        (fun y => (Dist.mass mu y * g y) *
          Finset.sum (Finset.univ : Finset alpha)
            (fun x => Dist.mass (K y) x * f x)) := by
    have h1 : Finset.sum (Finset.univ : Finset alpha)
        (fun x => Finset.sum (Finset.univ : Finset alpha)
          (fun y => (Dist.mass mu y * Dist.mass (K y) x) * (f x * g y))) =
        Finset.sum (Finset.univ : Finset alpha)
          (fun x => Finset.sum (Finset.univ : Finset alpha)
            (fun y => (Dist.mass mu y * g y) * (Dist.mass (K y) x * f x))) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [h1]
    rw [Dist.double_sum_pullout (a := fun y => Dist.mass mu y * g y)
        (b := fun x y => Dist.mass (K y) x * f x)]
  calc
    _ = Finset.sum (Finset.univ : Finset alpha)
        (fun x => Finset.sum (Finset.univ : Finset alpha)
          (fun y => (Dist.mass mu x * f x) * (Dist.mass (K x) y * g y))) :=
      hL
    _ = Finset.sum (Finset.univ : Finset alpha)
        (fun x => Finset.sum (Finset.univ : Finset alpha)
          (fun y => (Dist.mass mu y * Dist.mass (K y) x) * (f x * g y))) :=
      hSwap
    _ = Finset.sum (Finset.univ : Finset alpha)
        (fun y => (Dist.mass mu y * g y) *
          Finset.sum (Finset.univ : Finset alpha)
            (fun x => Dist.mass (K y) x * f x)) :=
      hPull
    _ = Finset.sum (Finset.univ : Finset alpha)
        (fun y => Finset.sum (Finset.univ : Finset alpha)
          (fun x => (Dist.mass mu y * g y) * (Dist.mass (K y) x * f x))) := by
      rw [Finset.sum_congr rfl fun y _ =>
          Finset.mul_sum (Finset.univ : Finset alpha)
            (fun x => Dist.mass (K y) x * f x) (Dist.mass mu y * g y)]
    _ = weightedInner mu g (applyFn K f) := hR.symm

/-- Detailed balance implies stationarity, as a `Stationary` certificate. -/
theorem stationary_of_detailedBalance
    [Fintype alpha] [DecidableEq alpha]
    (mu : Dist alpha) (K : FiniteKernel alpha alpha)
    (hdb : DetailedBalance mu K) : Stationary mu K := by
  unfold Stationary
  ext x
  exact detailedBalance_implies_stationary mu K hdb x

/-- The stationary-weighted bilinear form is symmetric:
`weightedInner mu f g = weightedInner mu g f`. -/
theorem weightedInner_comm [Fintype alpha] (mu : Dist alpha) (f g : alpha → Rat) :
    weightedInner mu f g = weightedInner mu g f := by
  simp only [weightedInner]
  apply Finset.sum_congr rfl
  intro x _
  ring

/-- The stationary-weighted bilinear form is linear in its second argument:
`weightedInner mu f (c • g) = c * weightedInner mu f g`. -/
theorem weightedInner_smul_right [Fintype alpha] (mu : Dist alpha)
    (f g : alpha → Rat) (c : Rat) :
    weightedInner mu f (c • g) = c * weightedInner mu f g := by
  have h (x : alpha) : Dist.mass mu x * f x * (c • g) x =
      c * (Dist.mass mu x * f x * g x) := by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [weightedInner]
  rw [Finset.sum_congr rfl (fun x _ => h x), ← Finset.mul_sum]

end Shufflemath
end
