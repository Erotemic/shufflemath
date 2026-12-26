module

public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# 500 cards in ten piles, both directions

Ten piles of 50; every route deals five cards of each pile to each pile.  Two routes come within 0.11
of uniform, three within 1.4e-3 and four within 2.5e-5.  Only numbers here; `PilePlans.lean` has the argument.
-/

namespace Shufflemath.HumanTime.FiveHundred

open FiniteDeck Finset Polynomial PilePlans

def table (_ _ : ℕ) : ℕ := 5

/-- Where the card now at place `x` was before the route. -/
def source (x : ℕ) : ℕ :=
  50 * ((x / 50 + x % 50 / 5) % 10) + 5 * ((10 - x % 50 / 5) % 10) + x % 5

lemma fits : PilePlans.Fits 500 10 (fun _ => 50) (· / 50) table source (504 / 1000) where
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
  symm _ _ := rfl
  row := by decide +kernel
  v0 := by norm_num
  var := by decide +kernel

lemma goes : Goes 500 50 10 (fun _ => 50) table Action.tallyOf
    (0, 9, 0, 0) (0, 90, 90, 89) (0, 0, 9, 0) where
  small := by decide +kernel
  start_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  route_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  finish_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  one := by decide +kernel

/-! ### Traces -/

/-- Bases for the numbers that hold the polynomials. -/
abbrev w₁ : ℕ := 2 ^ 128
abbrev w₂ : ℕ := 2 ^ 4800

/-- The tenth power of the row polynomial, at `w₂`. -/
def rows : ℕ := rowVal 50 w₁ (cellVal 5 w₁ ^ 10) w₂ ^ 10

lemma total_eq_digit (J : ℕ) :
    total univ (weight (sizes 10 fun _ => 50) fun i j : Fin 10 => table i j) J = J.factorial * digit w₂ rows J := by
  have small : (cell 5 ^ 10).eval 1 < w₁ := by rw [eval_pow, cell_eval]; decide +kernel
  have big : (cell 5 ^ 10).eval w₁ = cellVal 5 w₁ ^ 10 := by rw [eval_pow, cell_eval]
  rw [gen_weight (by simp [table]) J]
  simp only [table, sizes, prod_const, card_univ, Fintype.card_fin]
  rw [coeff_eq (w := w₂), eval_pow, row_eval small, big]
  · rfl
  · rw [eval_pow, row_eval small, big]; decide +kernel

/-- Traces less 1 on `J` cards, rounded up, as `(J, want J, m, e)` for `m / 10 ^ e`. -/
def traces : List (ℕ × ℕ × ℕ × ℕ) := [
    (1, 0, 0, 0), (2, 708, 3749, 7), (70, 756, 1505, 3), (90, 761, 3637, 3), (110, 766, 9156, 3),
    (120, 769, 1506, 2), (130, 772, 2557, 2), (140, 775, 4511, 2), (150, 779, 8306, 2),
    (160, 783, 1604, 1), (170, 787, 3260, 1), (180, 791, 7004, 1), (190, 796, 1598, 0),
    (200, 801, 3888, 0), (210, 807, 10160, 0), (220, 813, 28844, 0), (230, 819, 90832, 0),
    (240, 827, 328954, 0), (250, 835, 1439336, 0), (260, 845, 7934821, 0), (270, 856, 55936440, 0),
    (280, 869, 504879385, 0), (290, 883, 5863518529, 0), (310, 916, 1664009442268, 0),
    (320, 934, 40333534823938, 0), (330, 954, 1236135260406412, 0),
    (340, 975, 47515913865766169, 0), (360, 1021, 136032574622608738159, 0),
    (370, 1046, 9963220209818491373120, 0), (380, 1072, 893747996903535648487224, 0),
    (390, 1099, 96419102812924514476251169, 0), (400, 1127, 12623497229024401923427714401, 0),
    (420, 1186, 355700815603852780649934504263156, 0),
    (430, 1217, 76766567768313029267838890301028282, 0),
    (440, 1249, 18342595283411529245825958248295602230, 0),
    (450, 1281, 5341478336368674453870162378996319366969, 0),
    (460, 1314, 1563761250645418675276978035568678660731469, 0),
    (470, 1348, 559342977406555644656617775997833007272334261, 0),
    (480, 1382, 192442877777095702025908260889874030726308706101, 0),
    (490, 1414, 53116331718449977142689113832775837998421403652535, 0),
    (500, 1449, 22031075076781154118479828468474861116789218612477216, 0)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (0, 0), (3749, 7), (2752, 8), (1426, 9), (7497, 11), (4135, 12), (2430, 13),
    (1518, 14), (1007, 15), (7098, 17), (5209, 18), (4020, 19), (3295, 20), (2764, 21), (2455, 22),
    (2246, 23), (2153, 24), (2119, 25), (2194, 26), (2300, 27), (2544, 28), (2868, 29), (3334, 30),
    (4066, 31), (5052, 32), (6413, 33), (8495, 34), (1173, 34), (1642, 35), (2337, 36), (3453, 37),
    (5292, 38), (8403, 39), (1364, 39), (2212, 40), (3707, 41), (6415, 42), (1146, 42), (2110, 43),
    (4003, 44), (7515, 45), (1443, 45), (2849, 46), (5783, 47), (1206, 47), (2583, 48), (5679, 49),
    (1233, 49), (2723, 50), (6167, 51), (1432, 51), (3403, 52), (8281, 53), (2063, 53), (5134, 54),
    (1280, 54), (3260, 55), (8488, 56), (2259, 56), (6139, 57), (1705, 57), (4831, 58), (1346, 58),
    (3800, 59), (1095, 59), (3214, 60), (9626, 61), (2939, 61), (9147, 62)]

/-- Number of cards whose trace bounds `ev k`. -/
def viaLow : List ℕ := [
    0, 1, 2, 70, 90, 110, 120, 130, 140, 150, 160, 160, 170, 180, 180, 190, 190, 200, 200, 210,
    210, 210, 220, 220, 220, 230, 230, 230, 230, 240, 240, 240, 240, 240, 250, 250, 250, 250, 250,
    250, 250, 260, 260, 260, 260, 260, 260, 260, 270, 270, 270, 270, 270, 270, 270, 280, 280, 280,
    280, 280, 280, 280, 280, 290, 290, 290, 290, 290, 290, 290]

/-- The same for `k` in the tens. -/
def viaHigh : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 290, 310, 320, 330, 340, 360, 370, 380, 390, 400, 420, 430, 440, 460, 470,
    490, 500, 490, 480, 470, 460, 450, 440, 440, 440, 440, 440, 500, 470, 440, 430, 430, 430, 430,
    500, 500, 500, 500, 500, 470, 480, 490, 500, 500]

def evHigh : ℚ := 217 / 10 ^ 59

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 2 => 1006 / 10 ^ 4
  | 3 => 1325 / 10 ^ 6
  | 4 => 2489 / 10 ^ 8
  | 5 => 4807 / 10 ^ 10
  | _ => 1

lemma traces_ok : ∀ J ∈ traces.map (·.1), (total univ (weight (sizes 10 fun _ => 50) fun i j : Fin 10 => table i j) J : ℚ) /
    orders (sizes 10 fun _ => 50) - 1 ≤ trOf traces J := by
  intro J hJ
  rw [total_eq_digit]
  revert J
  decide +kernel

lemma rates : Rates 500 10 1 (traces.map (·.1)) (trOf traces) (evOf eigens) (evOf eigens)
    (viaOf 69 viaLow viaHigh) (wantOf traces) evHigh 69 160 far where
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
  | (50, 9) => (203243026 / 10 ^ 9, 52692968 / 10 ^ 9)
  | (50, 10) => (100900434 / 10 ^ 9, 19295052 / 10 ^ 9)
  | (50, 11) => (50360675 / 10 ^ 9, 7898036 / 10 ^ 9)
  | (50, 12) => (25169163 / 10 ^ 9, 3512477 / 10 ^ 9)
  | (50, 13) => (12583186 / 10 ^ 9, 1647155 / 10 ^ 9)
  | (50, 14) => (6291419 / 10 ^ 9, 796310 / 10 ^ 9)
  | (50, 15) => (3145688 / 10 ^ 9, 391339 / 10 ^ 9)
  | (50, 16) => (1572841 / 10 ^ 9, 193965 / 10 ^ 9)
  | (50, 17) => (786421 / 10 ^ 9, 96557 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(50, 9), (50, 10), (50, 11), (50, 12), (50, 13), (50, 14), (50, 15), (50, 16), (50, 17)],
    Deviates x.1 (504 / 1000) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Two routes. -/
def third_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun _ => 11)
    [fun _ => 9, fun u => if u < 4 then 10 else 9]

theorem third_reached : third_plan.Reaches 50 500 (1 / 3) (294, 189, 189, 178) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun _ => 11) (rs := [fun _ => 9, fun u => if u < 4 then 10 else 9])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem third : Between 500 (1 / 3) 300 1638 178 :=
  Reaches.between ⟨_, _, third_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_third_500 hc h hε

/-- Three routes. -/
def tenth_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun u => if u < 5 then 12 else 11)
    [fun _ => 11, fun _ => 10, fun _ => 9]

theorem tenth_reached : tenth_plan.Reaches 50 500 (1 / 10) (415, 279, 279, 267) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun u => if u < 5 then 12 else 11) (rs := [fun _ => 11, fun _ => 10, fun _ => 9])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem tenth : Between 500 (1 / 10) 376 2361 267 :=
  Reaches.between ⟨_, _, tenth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_tenth_500 hc h hε

/-- Three routes. -/
def hundredth_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun _ => 14)
    [fun u => if u < 2 then 14 else 13, fun _ => 13, fun _ => 12]

theorem hundredth_reached : hundredth_plan.Reaches 50 500 (1 / 100) (522, 279, 279, 267) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun _ => 14) (rs := [fun u => if u < 2 then 14 else 13, fun _ => 13, fun _ => 12])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem hundredth : Between 500 (1 / 100) 405 2682 267 :=
  Reaches.between ⟨_, _, hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500' hc h hε

/-- Four routes. -/
def thousandth_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun _ => 13)
    [fun _ => 15, fun u => if u < 2 then 17 else 16, fun _ => 14, fun _ => 11]

theorem thousandth_reached : thousandth_plan.Reaches 50 500 (1 / 1000) (692, 369, 369, 356) :=
  reached (fits.plan goes Script.tally_lens (rates.mixes fits traces_ok fun _ _ => .inl le_rfl) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun _ => 13) (rs := [fun _ => 15, fun u => if u < 2 then 17 else 16, fun _ => 14, fun _ => 11])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem thousandth : Between 500 (1 / 1000) 421 3552 356 :=
  Reaches.between ⟨_, _, thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500 hc h hε

end Shufflemath.HumanTime.FiveHundred
