module

public import Shufflemath.RiffleLaw

@[expose] public section

/-!
# Which observations preserve total variation?

For two finite laws, forgetting information can only decrease total variation.
If their likelihood ratio is a function of the observation, there is no loss.
In particular the number of inverse descents detects the entire distance of
a riffled deck from uniform.
-/

namespace Shufflemath

open Finset

namespace Dist

variable {α β : Type*} [Fintype α] [Fintype β]

/-- A deterministic observation cannot increase total variation. -/
theorem tv_map_le (p q : Dist α) (f : α → β) :
    tv (p.map f) (q.map f) ≤ tv p q := by
  classical
  unfold tv
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_fiberwise univ f (fun x => |mass p x - mass q x|)]
  refine sum_le_sum fun y _ => ?_
  rw [map_mass_eq_univ_fiber, map_mass_eq_univ_fiber, ← sum_filter, ← sum_filter, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- An observation that determines the likelihood ratio preserves total variation.
Stating the hypothesis as a product also handles points where both masses vanish. -/
theorem tv_map_eq_of_ratio (p q : Dist α) (f : α → β) (w : β → ℚ)
    (ratio : ∀ x, mass p x = w (f x) * mass q x) :
    tv (p.map f) (q.map f) = tv p q := by
  classical
  unfold tv
  congr 1
  rw [← Finset.sum_fiberwise univ f (fun x => |mass p x - mass q x|)]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mass_eq_univ_fiber, map_mass_eq_univ_fiber, ← sum_filter, ← sum_filter, ← sum_sub_distrib]
  have e (x) (hx : x ∈ univ.filter fun x => f x = y) :
      mass p x - mass q x = (w y - 1) * mass q x := by
    rw [ratio, (mem_filter.mp hx).2, sub_one_mul]
  rw [sum_congr rfl e, ← mul_sum, abs_mul, abs_of_nonneg (sum_nonneg fun x _ => mass_nonneg q x), mul_sum]
  exact sum_congr rfl fun x hx => by rw [e x hx, abs_mul, abs_of_nonneg (mass_nonneg q x)]

end Dist

namespace FiniteDeck

/-- Count adjacent labels that occur in the opposite order in the deck. -/
def inverseDescents {n : ℕ} (σ : Deck n) : Fin (n + 1) :=
  ⟨σ⁻¹.descentCount, by have := σ⁻¹.descentCount_le; omega⟩

/-- Even a player observing only inverse descents sees the full TV of repeated riffles. -/
theorem riffles_tv_inverseDescents (n r : ℕ) :
    Dist.tv ((powConv (singleRiffleLaw n) r).map inverseDescents)
      ((GSR.uniformDist (Deck n)).map inverseDescents) =
    Dist.tv (powConv (singleRiffleLaw n) r) (GSR.uniformDist (Deck n)) := by
  refine Dist.tv_map_eq_of_ratio _ _ _ (fun d : Fin (n + 1) =>
    ((2 ^ r + n - 1 - d.val).choose n : ℚ) / ((2 ^ r : ℕ) : ℚ) ^ n * n.factorial) fun σ => ?_
  rw [riffles_mass, GSR.mass_uniformDist, Fintype.card_perm, Fintype.card_fin,
    mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  simp only [inverseDescents, descentCount_eq_perm]
  rfl

end FiniteDeck

end Shufflemath
