module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Ordered samples from capped packets

For a threshold d, replace each list s, s-1, ..., 1 by the same list
floored at d. The product pays for any sample, with a factor d for each
unused entry. Concentrating cards in full packets can only increase it.
Taking d at the kth largest entry gives the product of the k largest.
-/

namespace Shufflemath.HumanTime.Packets

def stock (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s+1 => stock d s * max d (s+1)

def packed (m d p : ℕ) := stock d m ^ (p / m) * stock d (p % m)

def orders (n m k d : ℕ) := d ^ k * packed m d n / d ^ n

variable {m d p s n k : ℕ}

lemma stock_base (d s : ℕ) : d ^ s ≤ stock d s := by
  induction s with
  | zero => simp [stock]
  | succ s ih => rw [pow_succ, stock]; exact Nat.mul_le_mul ih (le_max_left _ _)

lemma stock_sample (d s k : ℕ) : s.descFactorial k * d ^ s ≤ d ^ k * stock d s := by
  induction s generalizing k with
  | zero => cases k <;> simp [stock]
  | succ s ih =>
    cases k with
    | zero => simpa using stock_base d (s+1)
    | succ k =>
      rw [Nat.succ_descFactorial_succ, pow_succ, pow_succ, stock]
      calc
        _ = (s.descFactorial k * d ^ s) * d * (s+1) := by ac_rfl
        _ ≤ (d ^ k * stock d s) * d * max d (s+1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (ih k)) (le_max_right _ _)
        _ = _ := by ac_rfl

private lemma shift (d x y b : ℕ) (h : x ≤ y) :
    stock d (x+b) * stock d y ≤ stock d x * stock d (y+b) := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, stock, stock, mul_right_comm, ← mul_assoc]
    exact Nat.mul_le_mul ih (max_le_max le_rfl (by omega))

private lemma combine (d s r : ℕ) : stock d s * stock d r ≤ stock d (s+r) := by
  rcases le_total s r with h|h
  · simpa [stock, Nat.add_comm r s] using shift d 0 r s (Nat.zero_le _)
  · simpa [stock, mul_comm] using shift d 0 s r (Nat.zero_le _)

private lemma block (hm : 0 < m) (d r h : ℕ) :
    packed m d (r + m*h) = stock d m ^ h * packed m d r := by
  simp only [packed, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left, pow_add]
  ac_rfl

lemma stock_packed (hm : 0 < m) (hs : s ≤ m) (d p : ℕ) :
    stock d s * packed m d p ≤ packed m d (s+p) := by
  have hr := Nat.mod_lt p hm
  generalize he : p % m = r at hr
  obtain ⟨h, rfl⟩ : ∃ h, p = r + m*h := ⟨p/m, by rw [← he, Nat.mod_add_div]⟩
  rw [block hm, ← add_assoc, block hm, mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [packed, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, pow_zero, one_mul]
  by_cases hsr : s+r < m
  · rw [packed, Nat.div_eq_of_lt hsr, Nat.mod_eq_of_lt hsr, pow_zero, one_mul]
    exact combine d s r
  let x := s+r-m
  have hx : x < m := by unfold x; omega
  conv_rhs => rw [show s+r = x + m*1 by unfold x; omega, block hm, pow_one,
    packed, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx, pow_zero, one_mul, mul_comm]
  have hh := shift d x r (m-r) (by unfold x; omega)
  rwa [show x + (m-r) = s by unfold x; omega, show r + (m-r) = m by omega] at hh

lemma le_orders {c : ℕ} (hm : 0 < m) (hd : 0 < d) (hp : p ≤ n)
    (h : c * d ^ p ≤ d ^ k * packed m d p) : c ≤ orders n m k d := by
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < d ^ n)).mpr
  induction n, hp using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    have step := (Nat.mul_le_mul_left (packed m d n) (stock_base d 1))
    rw [pow_one, mul_comm, mul_comm (packed m d n)] at step
    rw [pow_succ, ← mul_assoc]
    refine (Nat.mul_le_mul_right d ih).trans ?_
    rw [mul_assoc, mul_comm (packed m d n), Nat.add_comm n]
    exact Nat.mul_le_mul_left _ (step.trans (stock_packed hm hm d n))

end Shufflemath.HumanTime.Packets
