module

public import Shufflemath.HumanTime.EvenPiles

@[expose] public section

/-!
# 200 cards in four piles, both directions

Four piles of 50 and routes by a symmetric table of 12s and 13s.  Three routes come within 2.3e-3
of uniform and four within 4.4e-5.  Only numbers here; `EvenPiles.lean` has the argument.
-/

namespace Shufflemath.HumanTime.FourPiles

open FiniteDeck Finset Polynomial EvenPiles

def table (i j : ℕ) : ℕ := if decide (i < 2) = decide (j < 2) then 13 else 12

/-- Cards of pile `i` above its slice `e`. -/
def above (i e : ℕ) : ℕ := ((List.range e).map fun e => table i ((i + e) % 4)).sum

/-- Where the card now at place `x` was before the route: slices change places. -/
def source (x : ℕ) : ℕ :=
  let i := x / 50
  let e := ((List.range 3).filter fun e => above i (e + 1) ≤ x % 50).length
  let j := (i + e) % 4
  50 * j + above j ((4 - e) % 4) + (x % 50 - above i e)

lemma fits : EvenPiles.Fits 200 4 table source (1 / 4) 11 where
  size := by norm_num
  holds := by decide +kernel
  still := by decide +kernel
  start_eq := by decide +kernel
  route_eq := by decide +kernel
  finish_eq := by decide +kernel
  lt := by decide +kernel
  twice := by decide +kernel
  pairs := by decide +kernel
  symm := by decide
  row := by decide
  v0 := by norm_num
  start_runs := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  route_runs := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  finish_runs := ⟨by decide +kernel, rfl, by decide +kernel⟩
  one := by decide +kernel
  var := by decide +kernel

/-! ### Traces -/

/-- Bases for the numbers that hold the polynomials. -/
abbrev w₁ : ℕ := 2 ^ 256
abbrev w₂ : ℕ := 2 ^ 2048

/-- Product of the cells of a row, at `w₁`. -/
def cells : ℕ := (cellVal 13 w₁ * cellVal 12 w₁) ^ 2

/-- The fourth power of the row polynomial, at `w₂`. -/
def rows : ℕ := rowVal 50 w₁ cells w₂ ^ 4

lemma cells_eq (i : Fin 4) : ∏ j : Fin 4, cell (table i j) = (cell 13 * cell 12) ^ 2 := by
  fin_cases i <;> simp [Fin.prod_univ_four, table] <;> ring

lemma total_eq_digit (J : ℕ) :
    total univ (weight 50 fun i j : Fin 4 => table i j) J = J.factorial * digit w₂ rows J := by
  have small : ((cell 13 * cell 12) ^ 2).eval 1 < w₁ := by
    rw [eval_pow, eval_mul, cell_eval, cell_eval]; decide +kernel
  have big : ((cell 13 * cell 12) ^ 2).eval w₁ = cells := by
    rw [eval_pow, eval_mul, cell_eval, cell_eval]; rfl
  rw [gen_weight (by decide) J]
  simp only [cells_eq, prod_const, card_univ, Fintype.card_fin]
  rw [coeff_eq (w := w₂), eval_pow, row_eval small, big]
  · rfl
  · rw [eval_pow, row_eval small, big]; decide +kernel

/-- Traces minus 1, rounded up. -/
def tr : ℕ → ℚ
  | 1 => 1600000 / 10 ^ 9
  | 2 => 3498630 / 10 ^ 9
  | 3 => 5697834 / 10 ^ 9
  | 4 => 8199873 / 10 ^ 9
  | 5 => 1100734 / 10 ^ 8
  | 6 => 1412313 / 10 ^ 8
  | 7 => 1755049 / 10 ^ 8
  | 8 => 2129301 / 10 ^ 8
  | 34 => 2505860 / 10 ^ 7
  | 69 => 1366026 / 10 ^ 6
  | 88 => 3183965 / 10 ^ 6
  | 100 => 5697360 / 10 ^ 6
  | 108 => 8750805 / 10 ^ 6
  | 114 => 1248009 / 10 ^ 5
  | 119 => 1730341 / 10 ^ 5
  | 200 => 6748821
  | _ => 0

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def ev : ℕ → ℚ
  | 1 => 1600000 / 10 ^ 9
  | 2 => 4474072 / 10 ^ 10
  | 3 => 2620566 / 10 ^ 11
  | 4 => 1377422 / 10 ^ 12
  | 5 => 7662953 / 10 ^ 14
  | 6 => 4648446 / 10 ^ 15
  | 7 => 3095117 / 10 ^ 16
  | 8 => 2260671 / 10 ^ 17
  | _ => 0

/-- The same for more than 8 cards. -/
def evHigh : ℚ := 6 / 10 ^ 8

/-- Number of cards whose trace bounds `ev k`. -/
def best : ℕ → ℕ
  | 1 => 1 | 2 => 34 | 3 => 69 | 4 => 88 | 5 => 100 | 6 => 108 | 7 => 114 | _ => 119

/-- Distances of the ideal chain, rounded up. -/
def far : ℕ → ℚ
  | 3 => 2298 / 10 ^ 6
  | 4 => 44 / 10 ^ 6
  | _ => 1

lemma far_nonneg (k : ℕ) : 0 ≤ far k := by unfold far; split <;> norm_num

/-- Of 200 cards, more than 49 share a pile, so no statistic leaves fewer than 50 free: any
number is a lower bound on the dimension. -/
lemma grows : Grows 200 4 49 fun m => if m = 200 then 2 ^ 50 else 0 :=
  ⟨by decide, fun m _ f hf _ big _ => by
    have : m ≠ 200 := by omega
    simp [this]⟩

lemma rates : Rates 200 4 table (List.range 9 ++ [34, 69, 88, 100, 108, 114, 119, 200]) tr ev best
    evHigh 8 49 (fun m => if m = 200 then 2 ^ 50 else 0) far where
  pos := by norm_num
  tr_ok J hJ := by
    rw [total_eq_digit]
    revert J
    decide +kernel
  all := by decide
  few := by decide +kernel
  high0 := by norm_num [evHigh]
  side := by decide +kernel
  grows := grows
  top := by decide +kernel
  far_ok
    | 3 => .inr (by decide +kernel)
    | 4 => .inr (by decide +kernel)
    | 0 | 1 | 2 | _ + 5 => .inl le_rfl

/-! ### The plans -/

/-- Rounded-up errors of `r` passes over 50 cards: in full, and behind a route. -/
def pass50 : ℕ → ℚ × ℚ
  | 11 => (2029099 / 10 ^ 8, 213702 / 10 ^ 8)
  | 13 => (507469 / 10 ^ 8, 41968 / 10 ^ 8)
  | 15 => (126871 / 10 ^ 8, 9776 / 10 ^ 8)
  | 16 => (63436 / 10 ^ 8, 4829 / 10 ^ 8)
  | 17 => (31718 / 10 ^ 8, 2400 / 10 ^ 8)
  | _ => (1, 1)

lemma pass50_ok : ∀ r ∈ [11, 13, 15, 16, 17], Covers 50 (1 / 4) (pass50 r) r := by
  simp only [Covers, rifflePassTV, localTVNum, slicedTV, secondOrder, labelFiberNum,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Three routes. -/
theorem hundredth_reached : Reaches 50 200 (1 / 100) (220, 39, 39, 33) :=
  fits.reach far_nonneg (fun _ hK => rates.mixes fits hK) pass50_ok
    (r := fun _ => 16) (rs := [fun _ => 13, fun _ => 13, fun _ => 13])
    [] [fun _ => 16, fun _ => 13, fun _ => 13, fun _ => 13] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem hundredth : Between 200 (1 / 100) 119 816 33 :=
  hundredth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200' hc h hε

/-- Four routes. -/
theorem thousandth_reached : Reaches 50 200 (1 / 1000) (302, 51, 51, 44) :=
  fits.reach far_nonneg (fun _ hK => rates.mixes fits hK) pass50_ok
    (r := fun _ => 17) (rs := [![15, 16, 16, 16], ![15, 16, 16, 16], fun _ => 16, fun _ => 11])
    [fun _ => 17] [![15, 16, 16, 16], ![15, 16, 16, 16], fun _ => 16, fun _ => 11] rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem thousandth : Between 200 (1 / 1000) 128 1110 44 :=
  thousandth_reached.between (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200 hc h hε

end Shufflemath.HumanTime.FourPiles
