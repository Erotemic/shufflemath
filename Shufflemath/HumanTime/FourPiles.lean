module

public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# 200 cards in four piles, both directions

Four piles of 50 and routes by a symmetric table of 12s and 13s.  Three routes come within 2.3e-3
of uniform and four within 4.4e-5.  Only numbers here; `PilePlans.lean` has the argument.
-/

namespace Shufflemath.HumanTime.FourPiles

open FiniteDeck Finset Polynomial PilePlans

def table (i j : ℕ) : ℕ := if decide (i < 2) = decide (j < 2) then 13 else 12

/-- Cards of pile `i` above its slice `e`. -/
def above (i e : ℕ) : ℕ := ((List.range e).map fun e => table i ((i + e) % 4)).sum

/-- Where the card now at place `x` was before the route: slices change places. -/
def source (x : ℕ) : ℕ :=
  let i := x / 50
  let e := ((List.range 3).filter fun e => above i (e + 1) ≤ x % 50).length
  let j := (i + e) % 4
  50 * j + above j ((4 - e) % 4) + (x % 50 - above i e)

lemma fits : PilePlans.Fits 200 4 (fun _ => 50) (· / 50) table source (1 / 4) where
  size := by decide +kernel
  two := by decide +kernel
  place := by decide +kernel
  pl_lt := by decide +kernel
  holds := by decide +kernel
  still := by decide +kernel
  start_eq := by decide +kernel
  route_eq := by decide +kernel
  finish_eq := by decide +kernel
  lt := by decide +kernel
  twice := by decide +kernel
  pairs := by decide +kernel
  symm := by decide
  row := by decide +kernel
  v0 := by norm_num
  var := by decide +kernel

lemma goes : Goes 200 50 4 (fun _ => 50) table Action.tallyOf
    (0, 3, 0, 0) (0, 12, 12, 11) (0, 0, 3, 0) where
  small := by decide +kernel
  start_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  route_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  finish_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  one := by decide +kernel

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
    total univ (weight (sizes 4 fun _ => 50) fun i j : Fin 4 => table i j) J = J.factorial * digit w₂ rows J := by
  have small : ((cell 13 * cell 12) ^ 2).eval 1 < w₁ := by
    rw [eval_pow, eval_mul, cell_eval, cell_eval]; decide +kernel
  have big : ((cell 13 * cell 12) ^ 2).eval w₁ = cells := by
    rw [eval_pow, eval_mul, cell_eval, cell_eval]; rfl
  rw [gen_weight (by decide) J]
  simp only [cells_eq, sizes, prod_const, card_univ, Fintype.card_fin]
  rw [coeff_eq (w := w₂), eval_pow, row_eval small, big]
  · rfl
  · rw [eval_pow, row_eval small, big]; decide +kernel

/-- Traces less 1 on `J` cards, rounded up, as `(J, want J, m, e)` for `m / 10 ^ e`. -/
def traces : List (ℕ × ℕ × ℕ × ℕ) := [
    (1, 369, 1600, 6), (2, 373, 3499, 6), (3, 376, 5698, 6), (4, 378, 8200, 6), (5, 380, 1101, 5),
    (6, 381, 1413, 5), (7, 382, 1756, 5), (8, 384, 2130, 5), (9, 385, 2536, 5), (10, 385, 2974, 5),
    (11, 386, 3446, 5), (12, 387, 3950, 5), (13, 388, 4489, 5), (14, 389, 5062, 5),
    (15, 389, 5670, 5), (16, 390, 6313, 5), (17, 390, 6993, 5), (18, 391, 7711, 5),
    (19, 391, 8466, 5), (20, 392, 9260, 5), (21, 393, 1010, 4), (22, 393, 1097, 4),
    (23, 393, 1189, 4), (24, 394, 1285, 4), (25, 394, 1385, 4), (26, 395, 1490, 4),
    (27, 395, 1599, 4), (28, 396, 1713, 4), (29, 396, 1832, 4), (30, 396, 1956, 4),
    (31, 397, 2086, 4), (32, 397, 2220, 4), (33, 397, 2360, 4), (34, 398, 2506, 4),
    (35, 398, 2658, 4), (36, 398, 2816, 4), (37, 399, 2980, 4), (38, 399, 3151, 4),
    (39, 399, 3328, 4), (70, 408, 1428, 3), (90, 413, 3495, 3), (100, 416, 5698, 3),
    (110, 419, 9814, 3), (120, 423, 1856, 2), (130, 427, 4151, 2), (140, 433, 1211, 1),
    (150, 441, 4751, 1), (160, 451, 2484, 0), (170, 462, 16537, 0), (180, 474, 131381, 0),
    (190, 485, 1001788, 0), (200, 496, 6748820, 0)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (1600, 6), (4503, 7), (2623, 8), (1381, 9), (7664, 11), (4660, 12), (3145, 13),
    (2264, 14), (1825, 15), (1612, 16), (1483, 17), (1501, 18), (1659, 19), (1960, 20), (2343, 21),
    (3011, 22), (4145, 23), (6090, 24), (9271, 25), (1422, 25), (2308, 26), (3955, 27), (7140, 28),
    (1337, 28), (2470, 29), (4783, 30), (9690, 31), (2052, 31), (4443, 32), (9513, 33), (2120, 33),
    (4913, 34), (1183, 34), (2764, 35), (6078, 36), (1339, 36), (3049, 37), (7177, 38), (1746, 38)]

/-- Number of cards whose trace bounds `ev k`. -/
def viaLow : List ℕ := [
    0, 1, 30, 70, 90, 100, 110, 110, 120, 120, 130, 130, 130, 130, 140, 140, 140, 140, 140, 150,
    150, 150, 150, 150, 160, 160, 160, 160, 160, 170, 170, 170, 170, 170, 180, 200, 200, 200, 200,
    200]

/-- The same for `k` in the tens. -/
def viaHigh : List ℕ := [
    0, 0, 0, 0, 200, 200, 200, 200, 200, 200, 180, 170, 200, 200, 200, 200, 170, 180, 190, 200,
    200]

def evHigh : ℚ := 318 / 10 ^ 33

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 3 => 2308 / 10 ^ 6
  | 4 => 4418 / 10 ^ 8
  | _ => 1

lemma rates : Rates 200 4 (fun _ => 50) table (traces.map (·.1)) (trOf traces) (evOf eigens)
    (viaOf 39 viaLow viaHigh) (wantOf traces) evHigh 39 80 far where
  piles := by norm_num
  room := by norm_num
  tr_ok J hJ := by
    rw [total_eq_digit]
    revert J
    decide +kernel
  all := by decide +kernel
  via_ok := by decide +kernel
  one := by decide +kernel
  few := by decide +kernel
  high0 := by norm_num [evHigh]
  mid := by decide +kernel
  want_ok := by decide +kernel
  cols := by decide +kernel
  far_ok
    | 3 => .inr (by decide +kernel)
    | 4 => .inr (by decide +kernel)
    | 0 | 1 | 2 | _ + 5 => .inl le_rfl

/-! ### The plans -/

/-- Root mean square errors of `r` passes over `s` cards, rounded up: in full, and behind a route. -/
def pass : ℕ × ℕ → ℚ × ℚ
  | (50, 11) => (50360675 / 10 ^ 9, 4797450 / 10 ^ 9)
  | (50, 12) => (25169163 / 10 ^ 9, 1962184 / 10 ^ 9)
  | (50, 13) => (12583186 / 10 ^ 9, 872009 / 10 ^ 9)
  | (50, 14) => (6291419 / 10 ^ 9, 408737 / 10 ^ 9)
  | (50, 15) => (3145688 / 10 ^ 9, 197552 / 10 ^ 9)
  | (50, 16) => (1572841 / 10 ^ 9, 97072 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(50, 11), (50, 12), (50, 13), (50, 14), (50, 15), (50, 16)],
    Deviates x.1 (1 / 4) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Three routes. -/
def hundredth_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun _ => 16)
    [fun _ => 12, fun _ => 12, fun _ => 12]

theorem hundredth_reached : hundredth_plan.Reaches 50 200 (1 / 100) (208, 39, 39, 33) :=
  reached (fits.plan goes Script.tally_lens (fun _ hK => rates.mixes fits hK) (c := 2) (by norm_num) pass_ok
    (r := fun _ => 16) (rs := [fun _ => 12, fun _ => 12, fun _ => 12])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem hundredth : Between 200 (1 / 100) 128 780 33 :=
  Reaches.between ⟨_, _, hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200' hc h hε

/-- Four routes. -/
def thousandth_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun _ => 13)
    [fun _ => 15, fun u => if u < 3 then 15 else 14, fun _ => 15, fun _ => 11]

theorem thousandth_reached : thousandth_plan.Reaches 50 200 (1 / 1000) (275, 51, 51, 44) :=
  reached (fits.plan goes Script.tally_lens (fun _ hK => rates.mixes fits hK) (c := 2) (by norm_num) pass_ok
    (r := fun _ => 13) (rs := [fun _ => 15, fun u => if u < 3 then 15 else 14, fun _ => 15, fun _ => 11])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem thousandth : Between 200 (1 / 1000) 134 1029 44 :=
  Reaches.between ⟨_, _, thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200 hc h hε

end Shufflemath.HumanTime.FourPiles
