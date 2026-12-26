module

public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# 500 cards in ten piles, both directions

Ten piles of 50; every route deals five cards of each pile to each pile.  Three routes come within
3.5e-3 of uniform and four within 2.8e-5.  Statistics of up to 72 cards are bounded through the
trace on a few more cards, those of up to 353 cards by copies of one block, and those of nearly
all cards by many blocks (`grows`).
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
    (1, 0, 0, 0), (2, 609, 3749, 7), (3, 615, 1126, 6), (4, 619, 2252, 6), (5, 622, 3756, 6),
    (6, 624, 5640, 6), (7, 626, 7906, 6), (8, 628, 1056, 5), (9, 629, 1360, 5), (10, 631, 1703, 5),
    (11, 632, 2085, 5), (12, 633, 2507, 5), (13, 634, 2970, 5), (14, 635, 3474, 5),
    (15, 636, 4020, 5), (16, 636, 4608, 5), (17, 637, 5238, 5), (18, 638, 5913, 5),
    (19, 639, 6632, 5), (20, 639, 7397, 5), (21, 640, 8208, 5), (22, 640, 9066, 5),
    (23, 641, 9973, 5), (24, 641, 1093, 4), (25, 642, 1194, 4), (26, 642, 1300, 4),
    (27, 643, 1411, 4), (28, 643, 1528, 4), (29, 644, 1650, 4), (30, 644, 1778, 4),
    (31, 645, 1912, 4), (32, 645, 2053, 4), (33, 645, 2199, 4), (34, 646, 2352, 4),
    (35, 646, 2512, 4), (36, 647, 2678, 4), (37, 647, 2852, 4), (38, 647, 3033, 4),
    (39, 648, 3222, 4), (40, 648, 3418, 4), (41, 648, 3623, 4), (42, 649, 3836, 4),
    (43, 649, 4058, 4), (44, 649, 4289, 4), (45, 650, 4530, 4), (46, 650, 4780, 4),
    (47, 650, 5040, 4), (48, 651, 5311, 4), (49, 651, 5593, 4), (50, 651, 5886, 4),
    (51, 651, 6191, 4), (52, 652, 6509, 4), (53, 652, 6839, 4), (54, 652, 7182, 4),
    (55, 653, 7539, 4), (56, 653, 7911, 4), (57, 653, 8298, 4), (58, 653, 8700, 4),
    (59, 654, 9119, 4), (70, 657, 1505, 3), (90, 662, 3637, 3), (110, 667, 9156, 3),
    (120, 670, 1506, 2), (130, 673, 2557, 2), (140, 676, 4511, 2), (150, 680, 8306, 2),
    (160, 683, 1604, 1), (170, 688, 3260, 1), (180, 692, 7004, 1), (190, 697, 1598, 0),
    (200, 702, 3888, 0), (210, 707, 10160, 0), (220, 713, 28844, 0), (230, 720, 90832, 0),
    (240, 727, 328954, 0), (250, 736, 1439336, 0), (260, 746, 7934821, 0), (270, 757, 55936440, 0),
    (280, 770, 504879385, 0), (290, 784, 5863518529, 0), (310, 817, 1664009442268, 0),
    (320, 835, 40333534823938, 0), (330, 855, 1236135260406412, 0),
    (340, 876, 47515913865766169, 0), (350, 898, 2286990752516374343, 0),
    (370, 946, 9963220209818491373120, 0), (380, 972, 893747996903535648487224, 0),
    (390, 999, 96419102812924514476251169, 0), (400, 1028, 12623497229024401923427714401, 0),
    (410, 1057, 1949758946613578700426476976016, 0),
    (420, 1087, 355700815603852780649934504263156, 0),
    (430, 1118, 76766567768313029267838890301028282, 0),
    (440, 1149, 18342595283411529245825958248295602230, 0),
    (450, 1182, 5341478336368674453870162378996319366969, 0),
    (460, 1215, 1563761250645418675276978035568678660731469, 0),
    (470, 1249, 559342977406555644656617775997833007272334261, 0),
    (480, 1282, 192442877777095702025908260889874030726308706101, 0),
    (490, 1315, 53116331718449977142689113832775837998421403652535, 0),
    (500, 1350, 22031075076781154118479828468474861116789218612477216, 0)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (0, 0), (3749, 7), (2752, 8), (1426, 9), (7497, 11), (4135, 12), (2430, 13),
    (1518, 14), (1007, 15), (7098, 17), (5209, 18), (4020, 19), (3295, 20), (2764, 21), (2455, 22),
    (2246, 23), (2153, 24), (2119, 25), (2194, 26), (2300, 27), (2544, 28), (2868, 29), (3334, 30),
    (4066, 31), (5052, 32), (6413, 33), (8495, 34), (1173, 34), (1642, 35), (2337, 36), (3453, 37),
    (5292, 38), (8403, 39), (1364, 39), (2212, 40), (3707, 41), (6415, 42), (1146, 42), (2110, 43),
    (4003, 44), (7515, 45), (1443, 45), (2849, 46), (5783, 47), (1206, 47), (2583, 48), (5679, 49),
    (1233, 49), (2723, 50), (6167, 51), (1432, 51), (3403, 52), (8281, 53), (2063, 53), (5134, 54),
    (1280, 54), (3260, 55), (8488, 56), (2259, 56)]

/-- Number of cards whose trace bounds `ev k`. -/
def viaLow : List ℕ := [
    0, 1, 2, 70, 90, 110, 120, 130, 140, 150, 160, 160, 170, 180, 180, 190, 190, 200, 200, 210,
    210, 210, 220, 220, 220, 230, 230, 230, 230, 240, 240, 240, 240, 240, 250, 250, 250, 250, 250,
    250, 250, 260, 260, 260, 260, 260, 260, 260, 270, 270, 270, 270, 270, 270, 270, 280, 280, 280,
    280, 280]

/-- The same for `k` in the tens. -/
def viaHigh : List ℕ := [
    0, 0, 0, 0, 0, 0, 280, 290, 310, 320, 330, 340, 350, 370, 380, 390, 400, 420, 430, 440, 460,
    470, 490, 500, 500, 480, 460, 450, 440, 430, 420, 420, 410, 370, 500, 470, 440, 430, 430, 430,
    430, 500, 500, 500, 500, 500, 470, 480, 490, 500, 500]

def evHigh : ℚ := 639 / 10 ^ 52

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 3 => 3334 / 10 ^ 6
  | 4 => 2724 / 10 ^ 8
  | _ => 1

lemma rates : Rates 500 10 (fun _ => 50) table (traces.map (·.1)) (trOf traces) (evOf eigens)
    (viaOf 59 viaLow viaHigh) (wantOf traces) evHigh 59 170 far where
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
  | (50, 12) => (25169163 / 10 ^ 9, 3512477 / 10 ^ 9)
  | (50, 13) => (12583186 / 10 ^ 9, 1647155 / 10 ^ 9)
  | (50, 14) => (6291419 / 10 ^ 9, 796310 / 10 ^ 9)
  | (50, 16) => (1572841 / 10 ^ 9, 193965 / 10 ^ 9)
  | (50, 17) => (786421 / 10 ^ 9, 96557 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(50, 12), (50, 13), (50, 14), (50, 16), (50, 17)],
    Deviates x.1 (504 / 1000) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Three routes. -/
def hundredth_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun _ => 16)
    [fun u => if u < 8 then 14 else 13, fun _ => 14, fun _ => 14]

theorem hundredth_reached : hundredth_plan.Reaches 50 500 (1 / 100) (578, 279, 279, 267) :=
  reached (fits.plan goes Script.tally_lens (fun _ hK => rates.mixes fits hK) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun _ => 16) (rs := [fun u => if u < 8 then 14 else 13, fun _ => 14, fun _ => 14])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem hundredth : Between 500 (1 / 100) 405 2850 267 :=
  Reaches.between ⟨_, _, hundredth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500' hc h hε

/-- Four routes. -/
def thousandth_plan : Script (Slot 10) :=
  script 10 (fun _ => 50) table (fun _ => 14)
    [fun _ => 17, fun _ => 16, fun u => if u < 4 then 17 else 16, fun _ => 12]

theorem thousandth_reached : thousandth_plan.Reaches 50 500 (1 / 1000) (754, 369, 369, 356) :=
  reached (fits.plan goes Script.tally_lens (fun _ hK => rates.mixes fits hK) (c := 19 / 6) (by norm_num) pass_ok
    (r := fun _ => 14) (rs := [fun _ => 17, fun _ => 16, fun u => if u < 4 then 17 else 16, fun _ => 12])
    (by decide +kernel) (by decide +kernel)) (by decide +kernel)

theorem thousandth : Between 500 (1 / 1000) 421 3738 356 :=
  Reaches.between ⟨_, _, thousandth_reached⟩ (by norm_num) fun _ _ _ _ _ _ _ hc h hε => time_ge_500 hc h hε

end Shufflemath.HumanTime.FiveHundred
