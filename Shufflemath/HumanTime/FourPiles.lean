module

public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# 200 cards in four piles, both directions

Four piles of 50 and routes by a symmetric table of 12s and 13s.  Two routes come within 0.04
of uniform and three within 8.2e-4.  Only numbers here; `PilePlans.lean` has the argument.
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
    (1, 369, 1600, 6), (30, 396, 1956, 4), (70, 408, 1428, 3), (90, 413, 3495, 3),
    (100, 416, 5698, 3), (110, 419, 9814, 3), (120, 423, 1856, 2), (130, 427, 4151, 2),
    (140, 433, 1211, 1), (150, 441, 4751, 1), (160, 451, 2484, 0), (170, 462, 16537, 0),
    (180, 474, 131381, 0), (190, 485, 1001788, 0), (200, 496, 6748820, 0)]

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
    0, 0, 0, 0, 200, 200, 200, 200, 200, 200, 190, 180, 180, 200, 200, 200, 170, 180, 190, 200,
    200]

def evHigh : ℚ := 318 / 10 ^ 33

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 2 => 3739 / 10 ^ 5
  | 3 => 8155 / 10 ^ 7
  | 4 => 2308 / 10 ^ 8
  | 5 => 7852 / 10 ^ 10
  | _ => 1

lemma traces_ok : ∀ J ∈ traces.map (·.1), (total univ (weight (sizes 4 fun _ => 50) fun i j : Fin 4 => table i j) J : ℚ) /
    orders (sizes 4 fun _ => 50) - 1 ≤ trOf traces J := by
  intro J hJ
  rw [total_eq_digit]
  revert J
  decide +kernel

lemma rates : Rates 200 4 1 (traces.map (·.1)) (trOf traces) (evOf eigens) (evOf eigens)
    (viaOf 39 viaLow viaHigh) (wantOf traces) evHigh 39 70 far where
  piles := by norm_num
  room := by norm_num
  all := by decide +kernel
  via_ok := by decide +kernel
  few := by decide +kernel
  high0 := by norm_num [evHigh]
  mid := by decide +kernel
  want_ok := by decide +kernel
  cols := by decide +kernel
  top0 := by decide +kernel
  far_ok
    | 2 => .inr (by decide +kernel)
    | 3 => .inr (by decide +kernel)
    | 4 => .inr (by decide +kernel)
    | 5 => .inr (by decide +kernel)
    | 0 | 1 | _ + 6 => .inl le_rfl

/-! ### The plans -/

/-- Root mean square errors of `r` passes over `s` cards, rounded up: in full, and behind a route. -/
def pass : ℕ × ℕ → ℚ × ℚ
  | (50, 8) => (418332115 / 10 ^ 9, 138742186 / 10 ^ 9)
  | (50, 9) => (203243026 / 10 ^ 9, 40290624 / 10 ^ 9)
  | (50, 11) => (50360676 / 10 ^ 9, 4797451 / 10 ^ 9)
  | (50, 10) => (100900433 / 10 ^ 9, 13093879 / 10 ^ 9)
  | (50, 12) => (25169163 / 10 ^ 9, 1962184 / 10 ^ 9)
  | (50, 14) => (6291419 / 10 ^ 9, 408737 / 10 ^ 9)
  | (50, 17) => (786421 / 10 ^ 9, 48110 / 10 ^ 9)
  | (50, 18) => (393211 / 10 ^ 9, 23949 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(50, 8), (50, 9), (50, 11), (50, 10), (50, 12), (50, 14), (50, 17), (50, 18)],
    Deviates x.1 (1 / 4) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Two routes. -/
def third_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun _ => 10)
    [fun _ => 8, fun _ => 9]

theorem third_reached : third_plan.Reaches 50 200 (1 / 3) (108, 27, 27, 22) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 2) (by norm_num) pass_ok
    (r := fun _ => 10) (rs := [fun _ => 8, fun _ => 9])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem third : Between 200 (1 / 3) 91 432 22 :=
  Reaches.between ⟨_, _, third_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_200 hc h hε

/-- Two routes. -/
def tenth_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun u => if u < 3 then 12 else 11)
    [fun _ => 10, fun _ => 10]

theorem tenth_reached : tenth_plan.Reaches 50 200 (1 / 10) (127, 27, 27, 22) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 2) (by norm_num) pass_ok
    (r := fun u => if u < 3 then 12 else 11) (rs := [fun _ => 10, fun _ => 10])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem tenth : Between 200 (1 / 10) 115 489 22 :=
  Reaches.between ⟨_, _, tenth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_tenth_200 hc h hε

/-- Three routes. -/
def hundredth_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun _ => 12)
    [fun _ => 12, fun _ => 12, fun _ => 10]

theorem hundredth_reached : hundredth_plan.Reaches 50 200 (1 / 100) (184, 39, 39, 33) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 2) (by norm_num) pass_ok
    (r := fun _ => 12) (rs := [fun _ => 12, fun _ => 12, fun _ => 10])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem hundredth : Between 200 (1 / 100) 128 708 33 :=
  Reaches.between ⟨_, _, hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200' hc h hε

/-- Three routes. -/
def thousandth_plan : Script (Slot 4) :=
  script 4 (fun _ => 50) table (fun u => if u < 1 then 18 else 17)
    [fun _ => 17, fun _ => 17, fun _ => 14]

theorem thousandth_reached : thousandth_plan.Reaches 50 200 (1 / 1000) (261, 39, 39, 33) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 2) (by norm_num) pass_ok
    (r := fun u => if u < 1 then 18 else 17) (rs := [fun _ => 17, fun _ => 17, fun _ => 14])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem thousandth : Between 200 (1 / 1000) 134 939 33 :=
  Reaches.between ⟨_, _, thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_200 hc h hε

end Shufflemath.HumanTime.FourPiles
