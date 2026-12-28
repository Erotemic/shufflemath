module

public import Shufflemath.HumanTime.TwoDestinations
public import Shufflemath.HumanTime.MiddleFifty

@[expose] public section

/-! # Squared error budget for replacing two middle batches -/

namespace Shufflemath.HumanTime.InputPacket

open Equiv FiniteDeck PacketMoment

/-- R is the full second moment minus one. F is the same quantity
after forgetting both internal packet orders on each side. -/
def budget (a b t u r : ℕ) (W Z : ℚ) : ℚ :=
  Z * ((1 + batchChiSq a r) * (1 + batchChiSq b r) - 1) +
    (W-Z) * (PacketMoment.moment a t r * PacketMoment.moment b u r - 1)

lemma budget_le {a b t u r : ℕ} {W Z C M : ℚ}
    (z : 0 ≤ Z) (w : Z ≤ W)
    (ca : batchChiSq a r ≤ C) (cb : batchChiSq b r ≤ C)
    (ma : PacketMoment.moment a t r ≤ M) (mb : PacketMoment.moment b u r ≤ M) :
    budget a b t u r W Z ≤ Z * ((1+C)^2-1) + (W-Z) * (M^2-1) := by
  have c0 (s : ℕ) : 0 ≤ 1 + batchChiSq s r := by
    unfold batchChiSq meanSq
    positivity
  have m0 (s v : ℕ) : 0 ≤ PacketMoment.moment s v r := by
    unfold PacketMoment.moment
    positivity
  rw [budget,sq,sq]
  exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right
    (mul_le_mul (add_le_add_right ca _) (add_le_add_right cb _) (c0 b)
      ((c0 a).trans (add_le_add_right ca _))) _) z)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (mul_le_mul ma mb (m0 b u) ((m0 a t).trans ma)) _) (sub_nonneg.mpr w))

set_option maxRecDepth 8000 in
theorem chi_nine {a : ℕ} (h : a = 49 ∨ a = 50) : batchChiSq a 9 ≤ 414/10000 := by
  rcases h with rfl | rfl <;>
    simp only [batchChiSq,meanSq,allOrders,labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

theorem budget_seven {a b : ℕ} (ha : a = 49 ∨ a = 50) (hb : b = 49 ∨ b = 50) :
    budget a b 25 25 7 (10816/10000) (1664/100000) ≤ (2 * (149/1000))^2 := by
  have full {s : ℕ} (h : s = 49 ∨ s = 50) : batchChiSq s 7 ≤ 888/1000 := by
    rcases h with rfl | rfl
    · linarith only [chi.2]
    · exact chi.1.le
  have sets {s : ℕ} (h : s = 49 ∨ s = 50) : PacketMoment.moment s 25 7 ≤ 1021/1000 := by
    rcases h with rfl | rfl
    · exact middle_forty_nine.1
    · exact middle_fifty.1
  exact (budget_le (by norm_num) (by norm_num) (full ha) (full hb) (sets ha) (sets hb)).trans
    (by norm_num)

theorem budget_nine {a b : ℕ} (ha : a = 49 ∨ a = 50) (hb : b = 49 ∨ b = 50) :
    budget a b 25 25 9 (10816/10000) (1664/100000) ≤ (2 * (32/1000))^2 := by
  have sets {s : ℕ} (h : s = 49 ∨ s = 50) : PacketMoment.moment s 25 9 ≤ 100123/100000 := by
    rcases h with rfl | rfl
    · exact middle_forty_nine.2
    · exact middle_fifty.2
  exact (budget_le (by norm_num) (by norm_num) (chi_nine ha) (chi_nine hb) (sets ha) (sets hb)).trans
    (by norm_num)

end Shufflemath.HumanTime.InputPacket
