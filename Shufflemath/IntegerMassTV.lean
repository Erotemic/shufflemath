module

public import Shufflemath.Finite
public import Shufflemath.TotalVariation
public import Shufflemath.HumanTimeDyadic
public import Shufflemath.GSR

@[expose] public section

/-!
# Total variation from integer masses: a general exact-TV identity

For any finite type `α` of cardinality `M`, integer masses `k : α → Nat`
with positive total `D = ∑ x, k x`, the normalized distribution
`μ(x) = k(x)/D` satisfies the exact identity

`Dist.tv μ (uniformDist α) = (∑ x, |M·k(x) − D|) / (2·M·D)`,

i.e. half the L¹ distance from the uniform law, rescaled to integer masses.
This is the algebraic bridge that turns a concrete integer mass vector — a
GSR pass law, an Eulerian descent-class mass vector, a planner oracle — into
an exact `Dist.tv` identity, **without** specializing to any particular deck
size or permutation representation.

The proof routes through `HumanTime.tv_eq_sum_max` (`TV = ∑ max 0 (p − q)`),
the pointwise rescaling `max 0 (k/D − M⁻¹) = (|M·k − D| + (M·k − D))/(2·M·D)`,
and the vanishing of the signed-deviation sum `∑ (M·k x − D) = M·D − M·D = 0`.

This generalizes the scalar algebra already used pointwise in
`FiniteDeck.EulerianBridge.tv_pullLaw_uniform`; here it is proved once for
arbitrary finite `α`, ready to instantiate at `Perm (Fin n)` or `Fin (s!)`.
-/

namespace Shufflemath

open Shufflemath.Dist Shufflemath.HumanTime Shufflemath.GSR Finset

variable {α : Type*} [Fintype α] [Nonempty α]

omit [Nonempty α] in
/-- The normalized integer masses sum to one. -/
theorem mass_sum_one (k : α → Nat) (D : Nat) (hD : 0 < D) (hDsum : D = ∑ x, k x) :
    ∑ x : α, (k x : Rat) / (D : Rat) = 1 := by
  have hne : (D : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  have h1 : ∑ x : α, (k x : Rat) / (D : Rat) = (∑ x : α, (k x : Rat)) / (D : Rat) := by
    rw [Finset.sum_div]
  rw [h1, ← Nat.cast_sum, ← hDsum]
  exact div_self hne

/-- `max 0 z = (|z| + z) / 2`. -/
lemma max_zero_eq_half (z : Rat) : max (0 : Rat) z = (|z| + z) / 2 := by
  rcases le_total 0 z with hz | hz
  · rw [max_eq_right hz, abs_of_nonneg hz]; ring
  · rw [max_eq_left hz, abs_of_nonpos hz]; ring

/-- Pointwise rescaling: `max 0 (k x / D - M⁻¹) = (|M·k x - D| + (M·k x - D)) / (2·M·D)`,
where `M = Fintype.card α`. -/
lemma max_zero_div_sub_card (k : α → Nat) (D : Nat) (hD : 0 < D) (x : α) :
    max (0 : Rat) ((k x : Rat) / (D : Rat) - (Fintype.card α : Rat)⁻¹)
      = (|(Fintype.card α : Rat) * (k x : Rat) - (D : Rat)|
          + ((Fintype.card α : Rat) * (k x : Rat) - (D : Rat)))
        / (2 * (Fintype.card α : Rat) * (D : Rat)) := by
  have hM : (0 : Rat) < (Fintype.card α : Rat) := by exact_mod_cast Fintype.card_pos
  have hMD : (0 : Rat) < (Fintype.card α : Rat) * (D : Rat) := by positivity
  have hstep : (k x : Rat) / (D : Rat) - (Fintype.card α : Rat)⁻¹
      = ((Fintype.card α : Rat) * (k x : Rat) - (D : Rat))
        / ((Fintype.card α : Rat) * (D : Rat)) := by
    field_simp
  rw [hstep, max_zero_eq_half, abs_div, abs_of_pos hMD]
  field_simp

omit [Nonempty α] in
/-- The sum of the signed deviations `M·k x - D` vanishes. -/
lemma sum_signed_dev_zero (k : α → Nat) (D : Nat) (hDsum : D = ∑ x, k x) :
    ∑ x : α, ((Fintype.card α : Rat) * (k x : Rat) - (D : Rat)) = 0 := by
  have h1 : ∑ x : α, ((Fintype.card α : Rat) * (k x : Rat) - (D : Rat))
      = (Fintype.card α : Rat) * ∑ x : α, (k x : Rat) - ∑ x : α, (D : Rat) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h1]
  have h2 : ∑ x : α, (k x : Rat) = (D : Rat) := by
    rw [← Nat.cast_sum, hDsum]
  have h3 : ∑ x : α, (D : Rat) = (Fintype.card α : Rat) * (D : Rat) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2, h3]
  ring

/-- **General integer-mass TV theorem.**  For integer masses `k : α → Nat` with
positive total `D = ∑ k`, the normalized distribution `k/D` has total-variation
distance `∑ |M·k x - D| / (2·M·D)` from the uniform law, where `M = |α|`. -/
theorem tv_of_integer_masses (k : α → Nat) (D : Nat) (hD : 0 < D) (hDsum : D = ∑ x, k x) :
    Dist.tv
      (Dist.ofFun (fun x => (k x : Rat) / (D : Rat))
        (fun x => div_nonneg (Nat.cast_nonneg _) (by positivity))
        (mass_sum_one k D hD hDsum))
      (uniformDist α)
    = (∑ x : α, |(Fintype.card α : Rat) * (k x : Rat) - (D : Rat)|)
        / (2 * (Fintype.card α : Rat) * (D : Rat)) := by
  rw [tv_eq_sum_max _ _ (sum_mass _) (sum_mass _)]
  simp only [Dist.mass_ofFun, mass_uniformDist]
  rw [sum_congr rfl (fun x _ => max_zero_div_sub_card k D hD x),
      ← Finset.sum_div, Finset.sum_add_distrib, sum_signed_dev_zero k D hDsum, add_zero]

end Shufflemath