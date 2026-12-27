module

public import Shufflemath.HumanTime.RiffleNorm
public import Shufflemath.HumanTime.PairRow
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

lemma cardWays_le {y : ℕ} (hy : y < s) (r x : ℕ) : cardWays s y r x ≤ (2 ^ s) ^ r := by
  cases r with
  | zero => rw [cardWays]; split_ifs <;> simp
  | succ r =>
    rw [cardWays, pow_succ, ← cardWays_total hy r, sum_mul]
    exact sum_le_sum fun z hz => Nat.mul_le_mul_left _ (num_le _ _ (mem_range.mp hz))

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

/-- What has to be checked for `r` riffles of `s` cards, if big spaces have `D` dimensions, to leave at most `ν / 10 ^ 10`. -/
def NormOk (s D r ν : ℕ) : Prop :=
  cardSquares s r * 10 ^ 10 ≤ (10 ^ 10 + ν) * ((2 ^ s) ^ r) ^ 2 ∧
  s ^ 2 * 10 ^ 10 ≤ ν * ((2 ^ r) ^ ((s - 2) / 2)) ^ 2 ∧
  (let es := eulerRow s
   ∑ d ∈ range s, es.getD d 0 * (allOrders s (2 ^ r) d).natAbs ^ 2) * 10 ^ 10 + (s - 1) * 10 ^ 10 * (4 * ((2 ^ r) ^ s) ^ 2 * Nat.factorial s) ≤
    ν * D * (4 * ((2 ^ r) ^ s) ^ 2 * Nat.factorial s) + (s - 1) * 10 ^ 10 * cardSquares s r * (4 * Nat.factorial s)

instance (s D r ν : ℕ) : Decidable (NormOk s D r ν) := by unfold NormOk; infer_instance

/-- **What `r` riffles of `s` cards leave of a statistic of mean 0**, from the numbers. -/
theorem NormOk.riffle {a D r ν : ℕ} (h : NormOk s D r ν) (h4 : 4 ≤ s) (room : Roomy s a D) (many : a * a < s) (hD : 0 < D) (f : Perm (Fin s) → ℝ) :
    ∑ σ, push (fun q => dens s r q - 1) f σ ^ 2 ≤ ((ν / 10 ^ 10 : ℚ) : ℝ) * ∑ σ, f σ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine riffle_norm r h4 room many (by exact_mod_cast hD) ?_ ?_ ?_ f
  · rw [cardSquares_eq, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have : (cardSquares s r * 10 ^ 10 : ℚ) ≤ (10 ^ 10 + ν) * ((2 ^ s) ^ r) ^ 2 := by exact_mod_cast h1
    generalize (((2 : ℚ) ^ s) ^ r) ^ 2 = T at this ⊢
    linarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast h2
  · have : (meanSq s (2 ^ r) (allOrders s (2 ^ r)) - ((s : ℕ) - 1) * (cardSquares s r / ((2 ^ s) ^ r) ^ 2 - 1) : ℚ) ≤ ν / 10 ^ 10 * D := by
      have e : (((2 : ℚ) ^ s) ^ r) = (2 ^ r) ^ s := pow_right_comm _ _ _
      have h3' := (Nat.cast_le (α := ℚ)).mpr h3
      rw [e, meanSq]
      push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at h3' ⊢
      have T0 : (0 : ℚ) < ((2 ^ r) ^ s) ^ 2 := by positivity
      have F0 : (0 : ℚ) < Nat.factorial s := by positivity
      generalize (((2 : ℚ) ^ r) ^ s) ^ 2 = T at *
      generalize ((Nat.factorial s : ℕ) : ℚ) = F at *
      generalize (∑ d ∈ range s, _ : ℚ) = A at *
      generalize ((cardSquares s r : ℕ) : ℚ) = B at *
      rw [← sub_nonneg] at h3' ⊢
      have : (ν : ℚ) / 10 ^ 10 * D - (A / (4 * T * F) - (s - 1) * (B / T - 1)) =
          (ν * D * (4 * T * F) + (s - 1) * 10 ^ 10 * B * (4 * F) - (A * 10 ^ 10 + (s - 1) * 10 ^ 10 * (4 * T * F))) / (10 ^ 10 * (4 * T * F)) := by
        field_simp; ring
      rw [this]; exact div_nonneg (by linarith) (by positivity)
    rw [cardSquares_eq]
    exact_mod_cast this

set_option maxRecDepth 100000 in
lemma normOk : ∀ r ∈ Icc 6 12, NormOk 50 1175 r (normFifty r) := by decide +kernel

/-- **What `r` riffles of 50 cards leave of a statistic of mean 0**, for 6 to 12 riffles. -/
theorem riffle_fifty {r : ℕ} (hr : r ∈ Icc 6 12) (f : Perm (Fin 50) → ℝ) :
    ∑ σ, push (fun q => dens 50 r q - 1) f σ ^ 2 ≤ ((normFifty r / 10 ^ 10 : ℚ) : ℝ) * ∑ σ, f σ ^ 2 :=
  (normOk r hr).riffle (by norm_num) (by exact_mod_cast roomy_fifty) (by norm_num) (by norm_num) f

/-! ### 54 cards: a half of a deck of up to 100 cards, miscounted -/

lemma roomy_54 : Roomy 54 7 1377 := by
  intro f h7 h52
  by_cases last : f = 52
  · subst last
    norm_num [overlap, sum_range_succ, Nat.choose]
  · have nat : 1377 * (min f (54 - f) + 1) ≤ (f + min f (54 - f)).choose (min f (54 - f)) := by
      have h52 : f ≤ 51 := by omega
      clear last
      interval_cases f <;> decide +kernel
    refine (mul_le_mul_of_nonneg_left (overlap_le (min_le_left _ _)) (by norm_num)).trans ?_
    exact_mod_cast nat

set_option maxRecDepth 100000 in
lemma normOk_54 : NormOk 54 1377 7 8620700 := by decide +kernel

/-- **What 7 riffles of 54 cards leave of a statistic of mean 0.** -/
theorem riffle_54 (f : Perm (Fin 54) → ℝ) :
    ∑ σ, push (fun q => dens 54 7 q - 1) f σ ^ 2 ≤ ((8620700 / 10 ^ 10 : ℚ) : ℝ) * ∑ σ, f σ ^ 2 := by
  exact_mod_cast normOk_54.riffle (by norm_num) (by exact_mod_cast roomy_54) (by norm_num) (by norm_num) f

end Shufflemath.HumanTime
