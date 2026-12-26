module

public import Shufflemath.HumanTime.RiffleNorm
public import Shufflemath.HumanTime.PackedChain

@[expose] public section

/-!
# The norm of the riffles of 50 cards, in numbers

A row of the one-card kernel of one riffle has a short generating function (`pack_num`), so the kernel of `r` riffles costs Lean about `r s ^ 2`
products of large numbers (`cardSquares`).  With 1175 dimensions (`roomy_fifty`) this gives `riffle_fifty`: `r` riffles of a hand of 50 leave at most
the share `normFifty r` of the mean square of a statistic of mean 0.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {s : ℕ}

/-- Ways, out of `2 ^ s`, for a card to go from place `x` to place `y` in one riffle. -/
def num (s x y : ℕ) : ℕ := x.choose y * 2 ^ (s - 1 - x) + (s - 1 - x).choose (s - 1 - y) * 2 ^ x

lemma num_eq (x y : Fin s) : posMatrix (singleRiffleLaw s) x y = (num s x y : ℚ) / 2 ^ s := by
  have hx := x.isLt
  rw [posMatrix_singleRiffleLaw, num]
  have e1 : (2 : ℚ) ^ s = 2 ^ (x.val + 1) * 2 ^ (s - 1 - x) := by rw [← pow_add]; congr 1; omega
  have e2 : (2 : ℚ) ^ s = 2 ^ (s - x.val) * 2 ^ x.val := by rw [← pow_add]; congr 1; omega
  push_cast
  rw [add_div]
  congr 1
  · rw [e1]; field_simp
  · rw [e2]; field_simp

/-- The packed row. -/
def numRow (s W x : ℕ) : ℕ := (1 + W) ^ x * 2 ^ (s - 1 - x) + W ^ x * (1 + W) ^ (s - 1 - x) * 2 ^ x

lemma pack_num (W : ℕ) {x : ℕ} (hx : x < s) : pack W (num s x) s = numRow s W x := by
  simp only [pack, num, numRow, add_mul, sum_add_distrib]
  congr 1
  · rw [add_comm 1 W, add_pow, sum_mul]
    symm
    refine sum_subset_zero_on_sdiff (range_subset_range.mpr (by omega)) (fun y hy => ?_) fun y _ => by simp; ring
    simp only [mem_sdiff, mem_range] at hy
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [add_comm 1 W, add_pow, mul_sum, sum_mul]
    symm
    refine sum_bij_ne_zero (fun k _ _ => x + k) (fun k hk _ => ?_) (fun _ _ _ _ _ _ h => by omega) (fun y hy nz => ?_) fun k hk _ => ?_
    · simp only [mem_range] at hk ⊢; omega
    · have le : x ≤ y := by
        by_contra h
        exact nz (by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
      simp only [mem_range] at hy
      have e : s - 1 - y = s - 1 - x - (y - x) := by omega
      refine ⟨y - x, by rw [mem_range]; omega, ?_, by omega⟩
      rw [e, Nat.choose_symm (by omega)] at nz
      intro z; apply nz
      have : W ^ y = W ^ x * W ^ (y - x) := by rw [← pow_add]; congr 1; omega
      rw [this, ← z]; simp; ring
    · simp only [mem_range] at hk
      have e : s - 1 - (x + k) = s - 1 - x - k := by omega
      rw [e, Nat.choose_symm (by omega), pow_add]; simp; ring

/-- Ways, out of `2 ^ (s r)`, after `r` riffles from place `y`. -/
def cardWays (s y : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if x = y then 1 else 0
  | r + 1, x => ∑ z ∈ range s, cardWays s y r z * num s z x

lemma cardWays_eq (r : ℕ) (y x : Fin s) : (posMatrix (singleRiffleLaw s) ^ r) y x = (cardWays s y r x : ℚ) / (2 ^ s) ^ r := by
  induction r generalizing x with
  | zero => simp [cardWays, Matrix.one_apply, Fin.ext_iff, eq_comm]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, cardWays, ← Fin.sum_univ_eq_sum_range (fun z => cardWays s y r z * num s z x) s]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [ih, num_eq, pow_succ]; field_simp

lemma num_total {x : ℕ} (hx : x < s) : ∑ y ∈ range s, num s x y = 2 ^ s := by
  have := pack_num 1 hx
  simp only [pack, one_pow, mul_one, numRow, one_mul] at this
  rw [this, show (1 + 1 : ℕ) = 2 from rfl, ← pow_add, ← pow_add, show x + (s - 1 - x) = s - 1 by omega, show s - 1 - x + x = s - 1 by omega, ← two_mul,
    ← pow_succ']
  congr 1; omega

lemma cardWays_total {y : ℕ} (hy : y < s) (r : ℕ) : ∑ x ∈ range s, cardWays s y r x = (2 ^ s) ^ r := by
  induction r with
  | zero => simp [cardWays, hy]
  | succ r ih =>
    simp only [cardWays]
    rw [sum_comm, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [← mul_sum, num_total (mem_range.mp hz)]

/-- The same, packed. -/
def cardPacked (s W y : ℕ) : ℕ → ℕ
  | 0 => W ^ y
  | r + 1 => let G := cardPacked s W y r; ∑ z ∈ range s, G / W ^ z % W * numRow s W z

lemma num_le {z : ℕ} (hz : z < s) (x : ℕ) : num s z x ≤ 2 ^ s := by
  by_cases hx : x < s
  · rw [← num_total hz]; exact single_le_sum (f := num s z) (fun _ _ => Nat.zero_le _) (mem_range.mpr hx)
  · rw [num, Nat.choose_eq_zero_of_lt (by omega), show s - 1 - x = 0 by omega, Nat.choose_zero_right, zero_mul, zero_add, one_mul]
    exact Nat.pow_le_pow_right (by norm_num) hz.le

lemma cardWays_le {y : ℕ} (hy : y < s) (r x : ℕ) : cardWays s y r x ≤ (2 ^ s) ^ r := by
  cases r with
  | zero => rw [cardWays]; split_ifs <;> simp
  | succ r =>
    rw [cardWays, pow_succ, ← cardWays_total hy r, sum_mul]
    exact sum_le_sum fun z hz => Nat.mul_le_mul_left _ (num_le (mem_range.mp hz) x)

lemma cardPacked_eq {W y R : ℕ} (hy : y < s) (hW : (2 ^ s) ^ R < W) (r : ℕ) (le : r ≤ R) : cardPacked s W y r = pack W (cardWays s y r) s := by
  induction r with
  | zero => simp [cardPacked, pack, cardWays, hy]
  | succ r ih =>
    have small : ∀ x, cardWays s y r x < W := fun x =>
      (cardWays_le hy r x).trans_lt ((Nat.pow_le_pow_right (by positivity) (by omega)).trans_lt hW)
    simp only [cardPacked, ih (by omega)]
    simp only [pack, cardWays, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z hz => ?_
    have := pack_digit _ small s z (mem_range.mp hz)
    rw [pack] at this
    rw [this, ← pack_num W (mem_range.mp hz), pack, mul_sum]
    exact sum_congr rfl fun x _ => by ring

/-- Sum of the squares of the one-card kernel, times `4 ^ (s r)`. -/
def cardSquares (s r : ℕ) : ℕ :=
  let W := 2 ^ (s * r + 1)
  ∑ y ∈ range s, let G := cardPacked s W y r; ∑ x ∈ range s, (G / W ^ x % W) ^ 2

lemma cardSquares_eq (r : ℕ) : ∑ y : Fin s, ∑ x, (posMatrix (singleRiffleLaw s) ^ r) y x ^ 2 = (cardSquares s r : ℚ) / ((2 ^ s) ^ r) ^ 2 := by
  have hW : (2 ^ s) ^ r < 2 ^ (s * r + 1) := by rw [← pow_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  simp only [cardWays_eq, div_pow, ← sum_div]
  congr 1
  simp only [cardSquares]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range s, ((cardPacked s (2 ^ (s * r + 1)) y r / (2 ^ (s * r + 1)) ^ x % 2 ^ (s * r + 1) : ℕ) : ℚ) ^ 2) s]
  refine sum_congr rfl fun y _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun x => ((cardPacked s (2 ^ (s * r + 1)) y r / (2 ^ (s * r + 1)) ^ x % 2 ^ (s * r + 1) : ℕ) : ℚ) ^ 2) s]
  refine sum_congr rfl fun x _ => ?_
  rw [cardPacked_eq y.isLt hW r le_rfl, pack_digit _ (fun x => (cardWays_le y.isLt r x).trans_lt hW) s x x.isLt]

/-- 8 of 50 cards alike give 1175 dimensions. -/
lemma roomy_fifty : Roomy 50 7 1175 := by
  intro f h7 h48
  by_cases last : f = 48
  · subst last
    norm_num [overlap, sum_range_succ, Nat.choose]
  · have nat : 1175 * (min f (50 - f) + 1) ≤ (f + min f (50 - f)).choose (min f (50 - f)) := by
      have h48 : f ≤ 47 := by omega
      clear last
      interval_cases f <;> decide +kernel
    refine (mul_le_mul_of_nonneg_left (overlap_le (min_le_left _ _)) (by norm_num)).trans ?_
    exact_mod_cast nat

/-- Bounds for the share that is left, in units of `10 ^ -10`. -/
def normFifty : ℕ → ℕ
  | 6 => 84482460
  | 7 => 7331400
  | 8 => 1434180
  | 9 => 337760
  | 10 => 83197
  | 11 => 20723
  | 12 => 5176
  | _ => 10 ^ 10

/-- What has to be checked. -/
def NormOk (r : ℕ) : Prop :=
  cardSquares 50 r * 10 ^ 10 ≤ (10 ^ 10 + normFifty r) * ((2 ^ 50) ^ r) ^ 2 ∧
  50 ^ 2 * 10 ^ 10 ≤ normFifty r * ((2 ^ r) ^ 24) ^ 2 ∧
  (let es := eulerianCounts 50
   ∑ d ∈ range 50, es.getD d 0 * (allOrders 50 (2 ^ r) d).natAbs ^ 2) * 10 ^ 10 + 49 * 10 ^ 10 * (4 * ((2 ^ r) ^ 50) ^ 2 * Nat.factorial 50) ≤
    normFifty r * 1175 * (4 * ((2 ^ r) ^ 50) ^ 2 * Nat.factorial 50) + 49 * 10 ^ 10 * cardSquares 50 r * (4 * Nat.factorial 50)

instance (r : ℕ) : Decidable (NormOk r) := by unfold NormOk; infer_instance

set_option maxRecDepth 100000 in
lemma normOk : ∀ r ∈ Icc 6 12, NormOk r := by decide +kernel

/-- **What `r` riffles of 50 cards leave of a statistic of mean 0**, for 6 to 12 riffles. -/
theorem riffle_fifty {r : ℕ} (hr : r ∈ Icc 6 12) (f : Perm (Fin 50) → ℝ) :
    ∑ σ, push (fun q => dens 50 r q - 1) f σ ^ 2 ≤ ((normFifty r / 10 ^ 10 : ℚ) : ℝ) * ∑ σ, f σ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := normOk r hr
  refine riffle_norm r (by norm_num) roomy_fifty (by norm_num) (by norm_num) ?_ ?_ ?_ f
  · rw [cardSquares_eq, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : (cardSquares 50 r * 10 ^ 10 : ℚ) ≤ (10 ^ 10 + normFifty r) * ((2 ^ 50) ^ r) ^ 2 := by exact_mod_cast h1
    generalize (((2 : ℚ) ^ 50) ^ r) ^ 2 = T at this ⊢
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h2
  · have : (meanSq 50 (2 ^ r) (allOrders 50 (2 ^ r)) - ((50 : ℕ) - 1) * (cardSquares 50 r / ((2 ^ 50) ^ r) ^ 2 - 1) : ℚ) ≤ normFifty r / 10 ^ 10 * 1175 := by
      have e : (((2 : ℚ) ^ 50) ^ r) = (2 ^ r) ^ 50 := pow_right_comm _ _ _
      have h3' := (Nat.cast_le (α := ℚ)).mpr h3
      rw [e, meanSq]
      push_cast at h3' ⊢
      have T0 : (0 : ℚ) < ((2 ^ r) ^ 50) ^ 2 := by positivity
      have F0 : (0 : ℚ) < Nat.factorial 50 := by positivity
      generalize (((2 : ℚ) ^ r) ^ 50) ^ 2 = T at *
      generalize ((Nat.factorial 50 : ℕ) : ℚ) = F at *
      generalize (∑ d ∈ range 50, _ : ℚ) = A at *
      generalize ((cardSquares 50 r : ℕ) : ℚ) = B at *
      rw [← sub_nonneg] at h3' ⊢
      have : normFifty r / 10 ^ 10 * 1175 - (A / (4 * T * F) - (50 - 1) * (B / T - 1)) =
          (normFifty r * 1175 * (4 * T * F) + 49 * 10 ^ 10 * B * (4 * F) - (A * 10 ^ 10 + 49 * 10 ^ 10 * (4 * T * F))) / (10 ^ 10 * (4 * T * F)) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    rw [cardSquares_eq]
    exact_mod_cast this

end Shufflemath.HumanTime
