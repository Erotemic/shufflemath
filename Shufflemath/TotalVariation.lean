module

public import Shufflemath.Finite
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Sub.Basic

-- Only what the results use; the full file is `Earlier/TotalVariation.lean`.

@[expose] public section

namespace Shufflemath

/-- Exact total-variation distance for two rational finite vectors. -/
def vectorTV {alpha : Type*} [Fintype alpha]
    (p q : alpha -> Rat) : Rat :=
  (1 / 2 : Rat) *
    Finset.sum Finset.univ (fun x => |p x - q x|)

theorem vectorTV_nonneg {alpha : Type*} [Fintype alpha]
    (p q : alpha -> Rat) : 0 <= vectorTV p q := by
  unfold vectorTV
  positivity

namespace Dist

/-- Total variation on semantic exact finite distributions. -/
def tv {alpha : Type*} [Fintype alpha] (p q : Dist alpha) : Rat :=
  vectorTV (mass p) (mass q)

theorem tv_nonneg {alpha : Type*} [Fintype alpha] (p q : Dist alpha) :
    0 <= tv p q := by
  exact vectorTV_nonneg _ _

/-- Fubini for two finite univ-sums with one factor depending only on the
second index: `\sum_i \sum_j a_j b_{i j} = \sum_j a_j \sum_i b_{i j}`.
Used for all mass-exchange arguments in the contraction proofs. -/
theorem double_sum_pullout {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (a : beta → Rat) (b : alpha → beta → Rat) :
    (∑ i, ∑ j, a j * b i j) = ∑ j, a j * ∑ i, b i j := by
  classical
  have : (∑ i ∈ (Finset.univ : Finset alpha), ∑ j ∈ (Finset.univ : Finset beta), a j * b i j) =
        ∑ j ∈ (Finset.univ : Finset beta), a j * ∑ i ∈ (Finset.univ : Finset alpha), b i j := by
    classical
    induction (Finset.univ : Finset alpha) using Finset.induction with
    | empty => simp
    | insert c t hc ih =>
      rw [Finset.sum_insert hc]
      rw [ih]
      rw [← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun j _ =>
          (mul_add (a j) (b c j) (Finset.sum t (fun i => b i j))).symm]
      rw [Finset.sum_congr rfl fun j _ =>
          congrArg (fun u => a j * u) (Finset.sum_insert hc (f := fun i => b i j)).symm]
  simpa using this

/-! ## 4. Batch 2 (e) — the generic same-source coupling inequality -/

/- **Key fact (e)** — the generic same-source coupling inequality: the TV of
   two pushforwards from one source is at most the source-mass of the set on
   which the two maps disagree. (L1 proof: per-target fiber sums, mismatch
   factor, `abs_sub_le` + nonnegative triangle form, Fubini, `1/2` cancels
   against the two singleton indicators.) -/

/-- Pushforward by an *injective* deterministic map is TV-invariant: the contraction of
`tv_map_contraction` becomes an equality, because the only inequality in the proof
(`Finset.abs_sum_le_sum_abs`) is an equality when the inner sum runs over at most one
fiber element.  This is the lossless deck-map step of the §4.4 metric coupling. -/
theorem tv_map_eq_injective {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    (μ ν : Dist Ω) (f : Ω → X) (hinj : Function.Injective f) :
    Dist.tv (μ.map f) (ν.map f) = Dist.tv μ ν := by
  unfold Dist.tv vectorTV
  let Fμ (w : Ω) (x : X) : Rat := if f w = x then Dist.mass μ w else 0
  let Fν (w : Ω) (x : X) : Rat := if f w = x then Dist.mass ν w else 0
  let Δ (w : Ω) : Rat := Dist.mass μ w - Dist.mass ν w
  have hμ (x : X) : Dist.mass (μ.map f) x = (Finset.univ : Finset Ω).sum (fun w => Fμ w x) := by
    simpa [Fμ] using Dist.map_mass_eq_univ_fiber μ f x
  have hν (x : X) : Dist.mass (ν.map f) x = (Finset.univ : Finset Ω).sum (fun w => Fν w x) := by
    simpa [Fν] using Dist.map_mass_eq_univ_fiber ν f x
  have hsub (x : X) :
      (Finset.univ : Finset Ω).sum (fun w => Fμ w x) - (Finset.univ : Finset Ω).sum (fun w => Fν w x) =
        (Finset.univ : Finset Ω).sum (fun w => Fμ w x - Fν w x) := by
    rw [Finset.sum_sub_distrib]
  have habs (w : Ω) (x : X) : |Fμ w x - Fν w x| = (if f w = x then |Δ w| else 0) := by
    dsimp only [Fμ, Fν, Δ]
    by_cases hf : f w = x
    · simp [hf]
    · simp [hf]
  have heq : ∀ x : X,
      |(Finset.univ : Finset Ω).sum (fun w => Fμ w x - Fν w x)| =
        (Finset.univ : Finset Ω).sum (fun w => |Fμ w x - Fν w x|) := by
    intro x
    have hsum : (Finset.univ : Finset Ω).sum (fun w => Fμ w x - Fν w x) =
        (Finset.univ : Finset Ω).sum (fun w => (if f w = x then Δ w else 0)) := by
      apply Finset.sum_congr rfl; intro w _
      dsimp only [Fμ, Fν, Δ]
      by_cases hf : f w = x
      · simp [hf]
      · simp [hf]
    have hsumR : (Finset.univ : Finset Ω).sum (fun w => |Fμ w x - Fν w x|) =
        (Finset.univ : Finset Ω).sum (fun w => (if f w = x then |Δ w| else 0)) := by
      apply Finset.sum_congr rfl; intro w _
      exact habs w x
    rw [hsum, hsumR]
    by_cases hx : ∃ w₀ : Ω, f w₀ = x
    · obtain ⟨w₀, hw₀⟩ := hx
      have hval : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then Δ w else 0)) = Δ w₀ := by
        have h1 : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then Δ w else 0)) =
            (if f w₀ = x then Δ w₀ else 0) := by
          refine Finset.sum_eq_single (s := Finset.univ) (f := fun w => (if f w = x then Δ w else 0)) w₀ ?_ ?_
          · intro b _ hb
            have hfw : f b ≠ x := by
              intro hbe
              have : b = w₀ := hinj (hbe.trans hw₀.symm)
              exact hb this
            simp [hfw]
          · intro h
            exact (h (Finset.mem_univ w₀)).elim
        rw [h1, hw₀]
        simp
      have hvalR : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then |Δ w| else 0)) = |Δ w₀| := by
        have h2 : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then |Δ w| else 0)) =
            (if f w₀ = x then |Δ w₀| else 0) := by
          refine Finset.sum_eq_single (s := Finset.univ) (f := fun w => (if f w = x then |Δ w| else 0)) w₀ ?_ ?_
          · intro b _ hb
            have hfw : f b ≠ x := by
              intro hbe
              have : b = w₀ := hinj (hbe.trans hw₀.symm)
              exact hb this
            simp [hfw]
          · intro h
            exact (h (Finset.mem_univ w₀)).elim
        rw [h2, hw₀]
        simp
      rw [hval, hvalR]
    · have hfw : ∀ w : Ω, f w ≠ x := by
        intro w hw
        exact absurd ⟨w, hw⟩ hx
      have h0 : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then Δ w else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        simp [hfw w]
      have h0R : (Finset.univ : Finset Ω).sum (fun w => (if f w = x then |Δ w| else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro w _
        simp [hfw w]
      rw [h0, h0R]; simp
  calc
    _ = (1 / 2 : Rat) * (∑ x : X, |(∑ w : Ω, Fμ w x) - (∑ w : Ω, Fν w x)|) := by
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [hμ x, hν x]
    _ = (1 / 2 : Rat) * (∑ x : X, |(Finset.univ : Finset Ω).sum (fun w => Fμ w x - Fν w x)|) := by
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [hsub x]
    _ = (1 / 2 : Rat) * (∑ x : X, (Finset.univ : Finset Ω).sum (fun w => |Fμ w x - Fν w x|)) := by
      congr 1
      apply Finset.sum_congr rfl; intro x _
      rw [heq x]
    _ = (1 / 2 : Rat) * (∑ x : X, (Finset.univ : Finset Ω).sum (fun w => (if f w = x then |Δ w| else 0))) := by
      congr 1
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro w _
      exact habs w x
    _ = (1 / 2 : Rat) * (∑ w : Ω, (Finset.univ : Finset X).sum (fun x => (if f w = x then |Δ w| else 0))) := by
      congr 1
      rw [Finset.sum_comm]
    _ = (1 / 2 : Rat) * (∑ w : Ω, (if f w ∈ (Finset.univ : Finset X) then |Δ w| else 0)) := by
      congr 1
      apply Finset.sum_congr rfl; intro w _
      calc
        _ = (Finset.univ : Finset X).sum (fun x => (if x = f w then |Δ w| else 0)) := by
          apply Finset.sum_congr rfl; intro x _
          by_cases h : f w = x
          · simp [h]
          · have hn : ¬(x = f w) := fun h' => h (h'.symm)
            simp [h, hn]
        _ = (if f w ∈ (Finset.univ : Finset X) then |Δ w| else 0) := by
          simpa using Finset.sum_ite_eq' (Finset.univ : Finset X) (f w) (fun _ => |Δ w|)
    _ = (1 / 2 : Rat) * (∑ w : Ω, |Δ w|) := by
      congr 1
      apply Finset.sum_congr rfl; intro w _
      simp
    _ = Dist.tv μ ν := by
      simp [Dist.tv, vectorTV, Dist.mass, Δ]

/-- Total variation contracts under kernel application: pushing two distributions
through the same (row-stochastic) kernel cannot increase their TV distance.
`TV(Kμ, Kν) ≤ TV(μ, ν)`. Proof: pointwise triangle inequality in the weighted
form `|∑_j a_j w_j| ≤ ∑_j |a_j| w_j` for nonnegative weights, then Fubini
(double_sum_pullout) and the row-stochasticity `∑_i K(j, i) = 1`. -/
theorem kernel_contraction {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [DecidableEq alpha] [DecidableEq beta]
    (K : FiniteKernel alpha beta) (mu nu : Dist alpha) :
    tv (FiniteKernel.apply mu K) (FiniteKernel.apply nu K) ≤ tv mu nu := by
  simp only [tv, vectorTV, FiniteKernel.apply_mass]
  have hdiff : ∀ (i : beta), (∑ j, mass mu j * mass (K j) i) -
      (∑ j, mass nu j * mass (K j) i) =
      ∑ j, (mass mu j - mass nu j) * mass (K j) i := by
    intro i
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Finset.sum_congr rfl fun i _ => congrArg abs (hdiff i)]
  have hpointwise : ∀ (i : beta),
      |∑ j, (mass mu j - mass nu j) * mass (K j) i| ≤
      ∑ j, |mass mu j - mass nu j| * mass (K j) i := by
    intro i
    calc
      _ ≤ ∑ j, |((mass mu j - mass nu j) * mass (K j) i)| :=
          Finset.abs_sum_le_sum_abs
            (fun j => (mass mu j - mass nu j) * mass (K j) i) Finset.univ
      _ = ∑ j, |mass mu j - mass nu j| * mass (K j) i := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_mul, abs_of_nonneg (mass_nonneg (K j) i)]
  calc
    (1 / 2 : Rat) * ∑ i, |∑ j, (mass mu j - mass nu j) * mass (K j) i| ≤
        (1 / 2 : Rat) * ∑ i, ∑ j, |mass mu j - mass nu j| * mass (K j) i := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum
        intro i _
        exact hpointwise i
      · norm_num
    _ = (1 / 2 : Rat) * ∑ j, |mass mu j - mass nu j| * ∑ i, mass (K j) i := by
      apply congrArg _
      rw [double_sum_pullout (fun j => |mass mu j - mass nu j|)
          (fun i j => mass (K j) i)]
    _ = (1 / 2 : Rat) * ∑ j, |mass mu j - mass nu j| * 1 := by
      apply congrArg _
      apply Finset.sum_congr rfl
      intro j _
      rw [sum_mass]
    _ = (1 / 2 : Rat) * ∑ j, |mass mu j - mass nu j| := by
      apply congrArg _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_one]

/-- **Overlap identity.** For two exact finite probability laws `P`, `Q`
(total mass `1` each, by `sum_mass`), the TV distance equals one minus their
pointwise-overlap mass:
`tv P Q = 1 - ∑ x, min (mass P x) (mass Q x)`.
This is the standard `TV = 1 − overlap` fact, and it underlies the Dobrushin
coefficient bound `dobrushinCoeff K ≤ 1 − min_x mass (K x) z` (one term of the
overlap sum dominates at any fixed state `z`). -/
theorem tv_eq_one_sub_overlap {α : Type*} [Fintype α] (P Q : Dist α) :
    tv P Q = 1 - (Finset.univ : Finset α).sum (fun x => min (mass P x) (mass Q x)) := by
  rw [tv]
  have hsumP : (Finset.univ : Finset α).sum (fun x => mass P x) = 1 := sum_mass P
  have hsumQ : (Finset.univ : Finset α).sum (fun x => mass Q x) = 1 := sum_mass Q
  have hper : ∀ x : α, min (mass P x) (mass Q x) + (1 / 2 : Rat) * |mass P x - mass Q x| =
      (1 / 2 : Rat) * (mass P x + mass Q x) := by
    intro x
    by_cases h : mass P x ≤ mass Q x
    · have habs : |mass P x - mass Q x| = mass Q x - mass P x := by
        rw [← neg_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr h)]
      rw [min_eq_left h, habs]
      ring
    · have habs : |mass P x - mass Q x| = mass P x - mass Q x := by
        exact abs_of_nonneg (sub_nonneg.mpr (le_of_lt (not_le.mp h)))
      rw [min_eq_right (le_of_lt (not_le.mp h)), habs]
      ring
  set Smin := (Finset.univ : Finset α).sum (fun x => min (mass P x) (mass Q x))
  set Sabs := (Finset.univ : Finset α).sum (fun x => |mass P x - mass Q x|)
  have hsum : Smin + (1 / 2 : Rat) * Sabs = 1 := by
    calc
      _ = (Finset.univ : Finset α).sum (fun x => min (mass P x) (mass Q x) +
          (1 / 2 : Rat) * |mass P x - mass Q x|) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Finset.univ : Finset α).sum (fun x => (1 / 2 : Rat) * (mass P x + mass Q x)) :=
        Finset.sum_congr rfl (fun x _ => hper x)
      _ = (1 / 2 : Rat) * (Finset.univ : Finset α).sum (fun x => mass P x + mass Q x) := by
        rw [Finset.mul_sum]
      _ = (1 / 2 : Rat) * ((Finset.univ : Finset α).sum (fun x => mass P x) +
          (Finset.univ : Finset α).sum (fun x => mass Q x)) := by
        rw [Finset.sum_add_distrib]
      _ = (1 / 2 : Rat) * (1 + 1) := by rw [hsumP, hsumQ]
      _ = 1 := by ring
  rw [vectorTV]
  have hhalf : (1 / 2 : Rat) * Sabs = 1 - Smin := by linarith
  exact hhalf

end Dist

namespace MatrixTV

variable {alpha : Type*}

end MatrixTV

/-! ## F4.3: Fintype-free total variation on distribution supports

The `Dist.tv` above assumes a `Fintype` state space.  The F4.3 two-pile
`GSR` product kernel acts on `List (Fin n)`, which is **not** a `Fintype`,
so we work with the distribution's `Finsupp` weights and their finite
supports directly.  `tvFinsupp` is the same total-variation quantity,
summed over the finite union of the two supports instead of over
`Finset.univ`.  These lemmas are the Fintype-free analog of
`distProduct_tv_subadditive` and its components. -/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

end Shufflemath

end
