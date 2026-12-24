module

public import Shufflemath.HumanTime.EvenPiles

@[expose] public section

/-!
# 500 cards in ten piles, both directions

Ten piles of 50; every route deals five cards of each pile to each pile.  Three routes come within
3.5e-3 of uniform and four within 2.8e-5.  Statistics of up to 72 cards are bounded through the
trace on a few more cards, those of up to 353 cards by copies of one block, and those of nearly
all cards by many blocks (`grows`).
-/

namespace Shufflemath.HumanTime.FiveHundred

open FiniteDeck Finset Polynomial EvenPiles

def table (_ _ : ℕ) : ℕ := 5

/-- Where the card now at place `x` was before the route. -/
def source (x : ℕ) : ℕ :=
  50 * ((x / 50 + x % 50 / 5) % 10) + 5 * ((10 - x % 50 / 5) % 10) + x % 5

lemma fits : EvenPiles.Fits 500 10 table source (504 / 1000) 89 where
  size := by norm_num
  holds := by decide +kernel
  still := by decide +kernel
  start_eq := by decide +kernel
  route_eq := by decide +kernel
  finish_eq := by decide +kernel
  lt := by decide +kernel
  twice := by decide +kernel
  pairs := by decide +kernel
  symm _ _ := rfl
  row _ := by simp [table]
  v0 := by norm_num
  start_runs := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  route_runs := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  finish_runs := ⟨by decide +kernel, rfl, by decide +kernel⟩
  one := by decide +kernel
  var := by decide +kernel

/-! ### Traces -/

/-- Bases for the numbers that hold the polynomials. -/
abbrev w₁ : ℕ := 2 ^ 128
abbrev w₂ : ℕ := 2 ^ 4800

/-- The tenth power of the row polynomial, at `w₂`. -/
def rows : ℕ := rowVal 50 w₁ (cellVal 5 w₁ ^ 10) w₂ ^ 10

lemma total_eq_digit (J : ℕ) :
    total univ (weight 50 fun i j : Fin 10 => table i j) J = J.factorial * digit w₂ rows J := by
  have small : (cell 5 ^ 10).eval 1 < w₁ := by rw [eval_pow, cell_eval]; decide +kernel
  have big : (cell 5 ^ 10).eval w₁ = cellVal 5 w₁ ^ 10 := by rw [eval_pow, cell_eval]
  rw [gen_weight (by simp [table]) J]
  simp only [table, prod_const, card_univ, Fintype.card_fin]
  rw [coeff_eq (w := w₂), eval_pow, row_eval small, big]
  · rfl
  · rw [eval_pow, row_eval small, big]; decide +kernel

/-- Traces less 1 on `J` cards, rounded up, as `(m, e)` for `m / 10 ^ e`. -/
def traces : List (ℕ × ℕ) := [
    (0, 0), (3749, 7), (1126, 6), (2252, 6), (3756, 6), (5640, 6), (7906, 6), (1056, 5),
    (1360, 5), (1703, 5), (2085, 5), (2507, 5), (2970, 5), (3474, 5), (4020, 5), (4608, 5),
    (5238, 5), (5913, 5), (6632, 5), (7397, 5), (8208, 5), (9066, 5), (9973, 5), (1093, 4),
    (1194, 4), (1300, 4), (1411, 4), (1528, 4), (1650, 4), (1778, 4), (1912, 4), (2053, 4),
    (2199, 4), (2352, 4), (2512, 4), (2678, 4), (2852, 4), (3033, 4), (3222, 4), (3418, 4),
    (3623, 4), (3836, 4), (4058, 4), (4289, 4), (4530, 4), (4780, 4), (5040, 4), (5311, 4),
    (5593, 4), (5886, 4), (6191, 4), (6509, 4), (6839, 4), (7182, 4), (7539, 4), (7911, 4),
    (8298, 4), (8700, 4), (9119, 4), (9555, 4), (1001, 3), (1049, 3), (1098, 3), (1149, 3),
    (1202, 3), (1258, 3), (1316, 3), (1376, 3), (1439, 3), (1505, 3), (1573, 3), (1644, 3)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (3749, 7), (2795, 8), (1460, 9), (7607, 11), (4807, 12), (2522, 13), (1518, 14),
    (1036, 15), (7907, 17), (5988, 18), (4255, 19), (3295, 20), (2764, 21), (2500, 22),
    (2425, 23), (2516, 24), (2631, 25), (2477, 26), (2467, 27), (2592, 28), (2868, 29),
    (3334, 30), (4066, 31), (5190, 32), (6926, 33), (9647, 34), (1401, 34), (2118, 35),
    (3329, 36), (5436, 37), (8307, 38), (1204, 38), (1805, 39), (2798, 40), (4482, 41),
    (7410, 42), (1264, 42), (2223, 43), (4028, 44), (7515, 45), (1443, 45), (2849, 46),
    (5783, 47), (1206, 47), (2583, 48), (5679, 49), (1282, 49), (2965, 50), (7032, 51),
    (1672, 51), (3801, 52), (8846, 53), (2107, 53), (5134, 54), (1280, 54), (3260, 55),
    (8488, 56), (2259, 56), (6139, 57), (1705, 57), (4831, 58), (1398, 58), (4128, 59),
    (1244, 59), (3822, 60), (1199, 60), (3830, 61), (1248, 61), (4145, 62), (1404, 62),
    (4840, 63)]

def scaled (x : ℕ × ℕ) : ℚ := x.1 / 10 ^ x.2

def tr : ℕ → ℚ
  | 100 => 5716 / 10 ^ 3
  | 140 => 4511 / 10 ^ 2
  | 180 => 7004 / 10
  | 220 => 28844
  | 260 => 7934821
  | 280 => 504879385
  | 500 => 221 * 10 ^ 50
  | J => scaled (traces.getD (J - 1) (0, 0))

def ev (k : ℕ) : ℚ := scaled (eigens.getD (k - 1) (0, 0))

/-- Number of cards whose trace bounds `ev k`. -/
def best (k : ℕ) : ℕ :=
  if k ≤ 2 then k else if k = 3 then 60 else if k ≤ 6 then 100 else if k ≤ 10 then 140
  else if k ≤ 17 then 180 else if k ≤ 31 then 220 else if k ≤ 50 then 260 else 280

/-- The dimension that `m` cards must give, as a power of 2. -/
def bits (m : ℕ) : ℕ := (80 * m - 12113) / 100

lemma one_pile : ∀ f < 147, ∀ q < f,
    2 ^ bits (f + q) * (q + 1) * q.factorial ≤ (f + q).descFactorial q := by decide +kernel

lemma two_equal : ∀ f < 147, 2 ^ min ((160 * f + 99) / 100) (bits (10 * f)) * (f + 1) * f.factorial ≤
    (f + f).descFactorial f := by decide +kernel

lemma bits_add (f x : ℕ) : bits (f + f + x) ≤ (160 * f + 99) / 100 + bits x := by
  unfold bits
  rcases le_total (80 * x) 12113 with h | h
  · rw [Nat.sub_eq_zero_of_le h]; omega
  · obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le h
    rw [show 80 * (f + f + x) - 12113 = 160 * f + y by omega, show 80 * x - 12113 = y by omega]
    generalize 160 * f = a
    omega

lemma grows : Grows 500 10 146 fun m => 2 ^ bits m := by
  have ch : ∀ {n k x : ℕ}, x * k.factorial ≤ n.descFactorial k → x ≤ n.choose k := fun h => by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)
  refine ⟨by decide, fun m _ f hf m0 big fm => ?_⟩
  by_cases h : m - f < f
  · rw [min_eq_right h.le, Nat.sub_self]
    have := ch (one_pile f (by omega) (m - f) h)
    rw [Nat.add_sub_cancel' fm] at this ⊢
    simpa [bits] using this
  · rw [min_eq_left (by omega)]
    have a := ch (two_equal f (by omega))
    have b : bits m ≤ min ((160 * f + 99) / 100) (bits (10 * f)) + bits (m - f - f) := by
      rcases min_choice ((160 * f + 99) / 100) (bits (10 * f)) with e | e <;> rw [e]
      · have := bits_add f (m - f - f)
        rwa [show f + f + (m - f - f) = m by omega] at this
      · exact (Nat.div_le_div_right (by omega)).trans (Nat.le_add_right _ _)
    calc _ ≤ 2 ^ (min ((160 * f + 99) / 100) (bits (10 * f)) + bits (m - f - f)) * (f + 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos b)
      _ = 2 ^ min ((160 * f + 99) / 100) (bits (10 * f)) * (f + 1) * 2 ^ bits (m - f - f) := by
          rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ a

/-- Distances of the ideal chain, rounded up. -/
def far : ℕ → ℚ
  | 3 => 34102 / 10 ^ 7
  | 4 => 275 / 10 ^ 7
  | _ => 1

lemma far_nonneg (k : ℕ) : 0 ≤ far k := by unfold far; split <;> norm_num

lemma rates : Rates 500 10 table (List.range 73 ++ [100, 140, 180, 220, 260, 280, 500]) tr ev best
    (456 / 10 ^ 34) 72 146 (fun m => 2 ^ bits m) far where
  pos := by norm_num
  tr_ok J hJ := by
    rw [total_eq_digit]
    revert J
    decide +kernel
  all := by decide
  few := by decide +kernel
  high0 := by norm_num
  side := by decide +kernel
  grows := grows
  top := by decide +kernel
  far_ok
    | 3 => .inr (by decide +kernel)
    | 4 => .inr (by decide +kernel)
    | 0 | 1 | 2 | _ + 5 => .inl le_rfl

/-! ### The plans -/

/-- Rounded-up errors of `r` passes over 50 cards: in full, and behind a route. -/
def pass : ℕ → ℚ × ℚ
  | 14 => (253740 / 10 ^ 8, 39408 / 10 ^ 8)
  | 15 => (126871 / 10 ^ 8, 19465 / 10 ^ 8)
  | 16 => (63436 / 10 ^ 8, 9673 / 10 ^ 8)
  | 17 => (31718 / 10 ^ 8, 4822 / 10 ^ 8)
  | 18 => (15859 / 10 ^ 8, 2407 / 10 ^ 8)
  | _ => (1, 1)

lemma pass_ok : ∀ r ∈ [14, 15, 16, 17, 18], Covers 50 (504 / 1000) (pass r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Three routes; one pile of the last phase gets a pass less. -/
theorem hundredth_reached : Reaches 50 500 (1 / 100) (639, 279, 279, 267) :=
  fits.reach far_nonneg (fun _ hK => rates.mixes fits hK) pass_ok
    (r := fun _ => 18) (rs := [fun _ => 15, fun _ => 15, fun u => if u = 0 then 15 else 16])
    [] [fun _ => 18, fun _ => 15, fun _ => 15, fun u => if u = 0 then 15 else 16] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hundredth : Between 500 (1 / 100) 396 3033 267 :=
  hundredth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500' hc h hε

/-- Four routes. -/
theorem thousandth_reached : Reaches 50 500 (1 / 1000) (850, 369, 369, 356) :=
  fits.reach far_nonneg (fun _ hK => rates.mixes fits hK) pass_ok
    (r := fun _ => 17) (rs := [fun _ => 18, fun _ => 18, fun _ => 18, fun _ => 14])
    [fun _ => 17] [fun _ => 18, fun _ => 18, fun _ => 18, fun _ => 14] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem thousandth : Between 500 (1 / 1000) 400 4026 356 :=
  thousandth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500 hc h hε

end Shufflemath.HumanTime.FiveHundred
