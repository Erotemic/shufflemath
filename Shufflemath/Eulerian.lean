module

public import TauCeti.Combinatorics.Enumerative.Eulerian
public import Mathlib.Tactic

@[expose] public section

/-!
# How far riffles leave a deck from random, as a number to compute

`euler n d` counts the orders of `n` cards with `d` descents; `eulerRow n` lists them all, in a form that the kernel computes fast.  `rifflePassTV n r` is
the distance from uniform after `r` riffles of `n` cards (proved in `RiffleLaw.lean`), and it grows with `n` (`rifflePassTV_mono`).
-/

namespace Shufflemath.FiniteDeck

open Finset

/-! ### Descent counts -/

/-- Orders of `n` cards with `d` descents. -/
def euler : ℕ → ℕ → ℕ
  | 0, d => if d = 0 then 1 else 0
  | n + 1, 0 => euler n 0
  | n + 1, d + 1 => (d + 2) * euler n (d + 1) + (n - d) * euler n d

lemma euler_zero_of_lt : ∀ {n d : ℕ}, n < d → euler n d = 0
  | 0, d, h => by simp [euler]; omega
  | n + 1, d + 1, h => by
    rw [euler, euler_zero_of_lt (by omega : n < d + 1), euler_zero_of_lt (by omega : n < d), mul_zero, mul_zero, add_zero]

lemma euler_self : ∀ {n : ℕ}, 0 < n → euler n n = 0
  | n + 1, _ => by rw [euler, euler_zero_of_lt (by omega : n < n + 1)]; simp

/-- Sums over one row in terms of the row before. -/
lemma sum_euler_succ {R : Type*} [CommRing R] (n : ℕ) (g : ℕ → R) : ∑ d ∈ range (n + 2), (euler (n + 1) d : R) * g d =
    ∑ d ∈ range (n + 1), (euler n d : R) * ((d + 1) * g d + ((n - d : ℕ) : R) * g (d + 1)) := by
  have low : ∑ d ∈ range (n + 1), (euler n d : R) * ((d + 1) * g d) =
      ∑ d ∈ range (n + 1), (euler n (d + 1) : R) * ((d + 2) * g (d + 1)) + euler n 0 * g 0 := by
    have := sum_range_succ (fun d => (euler n d : R) * ((d + 1) * g d)) (n + 1)
    rw [euler_zero_of_lt (by omega : n < n + 1), Nat.cast_zero, zero_mul, add_zero] at this
    rw [← this, sum_range_succ']
    push_cast
    congr 1
    · exact sum_congr rfl fun d _ => by ring
    · ring
  rw [sum_range_succ']
  simp only [mul_add ((euler n _ : ℕ) : R)]
  rw [sum_add_distrib, low, add_right_comm, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun d _ => by rw [euler]; push_cast; ring

lemma choose_step {n t d : ℕ} (h : d ≤ n) :
    (d + 1) * (t + (n + 1) - d).choose (n + 1) + (n - d) * (t + (n + 1) - (d + 1)).choose (n + 1) = (t + 1) * (t + n - d).choose n := by
  rw [show t + (n + 1) - d = t + n - d + 1 by omega, show t + (n + 1) - (d + 1) = t + n - d by omega, Nat.choose_succ_succ']
  by_cases c : t < d
  · rw [Nat.choose_eq_zero_of_lt (by omega : t + n - d < n), Nat.choose_eq_zero_of_lt (by omega : t + n - d < n + 1)]; simp
  · have e := Nat.choose_succ_right_eq (t + n - d) n
    rw [show t + n - d - n = t - d by omega] at e
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp c)
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left] at e
    rw [Nat.add_sub_cancel_left]
    linear_combination e

/-- The recursion counts descents. -/
theorem eulerianNumber_eq : ∀ n d : ℕ, TauCeti.eulerianNumber n d = euler n d
  | 0, 0 => by simp [euler]
  | 0, d + 1 => by rw [TauCeti.eulerianNumber_eq_zero_of_sub_one_lt (by omega)]; simp [euler]
  | n + 1, 0 => by rw [TauCeti.eulerianNumber_zero_right, euler, ← eulerianNumber_eq n 0, TauCeti.eulerianNumber_zero_right]
  | n + 1, d + 1 => by rw [TauCeti.eulerianNumber_succ_succ, euler, eulerianNumber_eq n (d + 1), eulerianNumber_eq n d]

/-! ### Rows as lists -/

/-- `k v`, with `v` evaluated first. -/
def evalFirst {α : Type} (v : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) v

@[simp] lemma evalFirst_eq {α : Type} (v : ℕ) (k : ℕ → α) : evalFirst v k = k v := by cases v <;> rfl

/-- From the entries `d, d + 1, ...` of the row before, `prev` being entry `d - 1`; `n` cards after this one. -/
def nextRow (n : ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: xs, d, prev => evalFirst ((d + 1) * x + (n - d) * prev) fun v => v :: nextRow n xs (d + 1) x

/-- The descent counts of `n` cards. -/
def eulerRow : ℕ → List ℕ
  | 0 | 1 => [1]
  | n + 2 => nextRow (n + 2) (eulerRow (n + 1) ++ [0]) 0 0

lemma nextRow_eq (n : ℕ) : ∀ m d : ℕ, nextRow (n + 1) ((List.range' d m).map (euler n)) d (if d = 0 then 0 else euler n (d - 1)) =
    (List.range' d m).map (euler (n + 1))
  | 0, _ => rfl
  | m + 1, d => by
    have := nextRow_eq n m (d + 1)
    simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at this
    rw [List.range'_succ, List.map_cons, List.map_cons, nextRow, evalFirst_eq, this]
    congr 1
    cases d with
    | zero => simp [euler]
    | succ d => simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]; rw [euler, Nat.add_sub_add_right]

lemma eulerRow_eq : ∀ n : ℕ, eulerRow n = (List.range (max 1 n)).map (euler n)
  | 0 => by simp [eulerRow, euler]
  | 1 => by simp [eulerRow, euler]
  | n + 2 => by
    have pad : eulerRow (n + 1) ++ [0] = (List.range' 0 (n + 2)).map (euler (n + 1)) := by
      rw [eulerRow_eq (n + 1), ← List.range_eq_range', List.range_succ, List.map_append, List.map_singleton, euler_self (Nat.succ_pos n),
        show max 1 (n + 1) = n + 1 by omega]
    have := nextRow_eq (n + 1) (n + 2) 0
    rw [ite_eq_left rfl] at this
    rw [eulerRow, pad, this, ← List.range_eq_range', show max 1 (n + 2) = n + 2 by omega]

lemma eulerRow_getD {n d : ℕ} (h : d < max 1 n) : (eulerRow n).getD d 0 = euler n d := by
  rw [eulerRow_eq, List.getD_eq_getElem?_getD]; simp [h]

/-! ### The distance -/

/-- Words of `n` letters out of `a` that sort to a given order with `d` descents. -/
def labelFiberNum (n a d : ℕ) : ℕ := (a + n - 1 - d).choose n

/-- `|x - y|`. -/
def absDiff (x y : ℕ) : ℕ := max x y - min x y

def localTVNum (n a : ℕ) : ℕ :=
  let es := eulerRow n
  ∑ d ∈ range (max 1 n), es.getD d 0 * absDiff (n.factorial * labelFiberNum n a d) (a ^ n)

def localTVDen (n a : ℕ) : ℕ := 2 * n.factorial * a ^ n

/-- **The distance from uniform after `t` riffles of `s` cards.** -/
def rifflePassTV (s t : ℕ) : ℚ := (localTVNum s (2 ^ t) : ℚ) / localTVDen s (2 ^ t)

lemma rifflePassTV_eq_sum {n : ℕ} (hn : 0 < n) (r : ℕ) : rifflePassTV n r =
    (∑ d ∈ range (n + 1), (euler n d : ℚ) * |((2 ^ r - 1 + n - d).choose n : ℚ) / (2 ^ r) ^ n - 1 / n.factorial|) / 2 := by
  have pos : 0 < 2 ^ r := by positivity
  have fac : (0 : ℚ) < n.factorial := by exact_mod_cast n.factorial_pos
  have pow : (0 : ℚ) < (2 ^ r) ^ n := by positivity
  rw [rifflePassTV, localTVNum, localTVDen, show max 1 n = n by omega, sum_range_succ, euler_self hn, Nat.cast_zero, zero_mul, add_zero]
  push_cast
  rw [sum_div, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have e := eulerRow_getD (n := n) (d := d) (by have := mem_range.mp hd; omega)
  have a : ((absDiff (n.factorial * labelFiberNum n (2 ^ r) d) ((2 ^ r) ^ n) : ℕ) : ℚ) =
      |(n.factorial : ℚ) * (2 ^ r - 1 + n - d).choose n - (2 ^ r) ^ n| := by
    rw [absDiff, Nat.cast_sub (min_le_max), Nat.cast_max, Nat.cast_min, max_sub_min_eq_abs', labelFiberNum,
      show 2 ^ r + n - 1 - d = 2 ^ r - 1 + n - d by omega]
    push_cast; rfl
  rw [e, a, show ((2 ^ r - 1 + n - d).choose n : ℚ) / (2 ^ r) ^ n - 1 / n.factorial =
    (n.factorial * (2 ^ r - 1 + n - d).choose n - (2 ^ r) ^ n) / (n.factorial * (2 ^ r) ^ n) by field_simp, abs_div, abs_of_pos (mul_pos fac pow)]
  field_simp

/-- **Riffles leave a smaller deck at least as close to uniform.** -/
theorem rifflePassTV_mono {n m : ℕ} (hn : 0 < n) (h : n ≤ m) (r : ℕ) : rifflePassTV n r ≤ rifflePassTV m r := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m nm ih =>
    refine ih.trans ?_
    have hm : 0 < m := by omega
    rw [rifflePassTV_eq_sum hm, rifflePassTV_eq_sum (Nat.succ_pos m)]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    rw [sum_euler_succ m fun d => |((2 ^ r - 1 + (m + 1) - d).choose (m + 1) : ℚ) / (2 ^ r) ^ (m + 1) - 1 / (m + 1).factorial|]
    refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have dm : d ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hd)
    have step := choose_step (t := 2 ^ r - 1) dm
    rw [Nat.sub_add_cancel Nat.one_le_two_pow] at step
    have step : ((d : ℚ) + 1) * (2 ^ r - 1 + (m + 1) - d).choose (m + 1) + ((m - d : ℕ) : ℚ) * (2 ^ r - 1 + (m + 1) - (d + 1)).choose (m + 1) =
        2 ^ r * (2 ^ r - 1 + m - d).choose m := by exact_mod_cast step
    have c : ((m - d : ℕ) : ℚ) = m - d := Nat.cast_sub dm
    have fac : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have key : ((2 ^ r - 1 + m - d).choose m : ℚ) / (2 ^ r) ^ m - 1 / m.factorial =
        (d + 1) * (((2 ^ r - 1 + (m + 1) - d).choose (m + 1) : ℚ) / (2 ^ r) ^ (m + 1) - 1 / (m + 1).factorial) +
          ((m - d : ℕ) : ℚ) * (((2 ^ r - 1 + (m + 1) - (d + 1)).choose (m + 1) : ℚ) / (2 ^ r) ^ (m + 1) - 1 / (m + 1).factorial) := by
      have e : ((2 ^ r - 1 + m - d).choose m : ℚ) / (2 ^ r) ^ m = (2 ^ r * (2 ^ r - 1 + m - d).choose m) / (2 ^ r) ^ (m + 1) := by
        rw [pow_succ]; field_simp
      have f : (1 : ℚ) / m.factorial = (m + 1) / (m + 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; field_simp
      rw [e, ← step, f, c]
      ring
    rw [key]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ d + 1), abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((m - d : ℕ) : ℚ))]

end Shufflemath.FiniteDeck
