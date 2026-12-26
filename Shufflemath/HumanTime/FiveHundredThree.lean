module

public import Shufflemath.HumanTime.PilePlans

@[expose] public section

/-!
# 503 cards in eleven unequal piles, both directions

Eight piles of 46 cards and three of 45, none above 47; a route deals four or five cards of each
pile to each pile.  The prices depend on the sizes of the piles (`sizeDependent`), so a plan is
timed action by action: `weights` are the prices in units of 1/150 s.
-/

namespace Shufflemath.HumanTime.FiveHundredThree

open FiniteDeck Finset Polynomial PilePlans

def sz (i : ℕ) : ℕ := if i < 8 then 46 else 45

/-- The pile of a place. -/
def pl (x : ℕ) : ℕ := if x < 368 then x / 46 else 8 + (x - 368) / 45

/-- The first place of a pile. -/
def first (i : ℕ) : ℕ := 46 * i - (i - 8)

def table (i j : ℕ) : ℕ :=
  if i < 8 ∧ j < 8 ∧ (i + j) % 8 < 2 ∨ 8 ≤ i ∧ i = j then 5 else 4

/-- Cards of pile `i` in its first `e` slices. -/
def upTo (i e : ℕ) : ℕ := ((List.range e).map fun x => table i ((i + x) % 11)).sum

/-- Where the card now at place `x` was before the route. -/
def source (x : ℕ) : ℕ :=
  let i := pl x
  let y := x - first i
  let e := (List.range 10).countP fun e => upTo i (e + 1) ≤ y
  let j := (i + e) % 11
  first j + upTo j ((11 - e) % 11) + y - upTo i e

set_option maxHeartbeats 1000000 in -- all of it is arithmetic for the kernel
lemma fits : PilePlans.Fits 503 11 sz pl table source (3 / 5) where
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
  symm := by decide +kernel
  row := by decide +kernel
  v0 := by norm_num
  var := by decide +kernel

/-! ### Prices -/

/-- `sizeDependent` in units of 1/150 s. -/
def weights : Action.Weights where
  riffle s := 150 + 15 * s
  cut s k := 300 + 30 * min k (s - k)
  stack a b := 150 + 3 * (a + b)
  move s := 150 + 5 * s

def seconds : ℕ × ℕ × ℕ × ℕ →+ ℚ where
  toFun x := (x.1 + x.2.1 + x.2.2.1 + x.2.2.2 : ℕ) / 150
  map_zero' := by norm_num
  map_add' x y := by push_cast [Prod.fst_add, Prod.snd_add]; ring

lemma seconds_weigh (a : Action (Slot 11)) (s : Slot 11 → ℕ) (h : a.Ok 47 s) :
    a.costOf sizeDependent s = seconds (a.weigh weights s) := by
  cases a with
  | riffle i =>
    simp only [Action.costOf, Action.weigh, seconds, weights, sizeDependent, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    push_cast; ring
  | cut i j k =>
    have := h.2.2.2.le
    simp only [Action.costOf, Action.weigh, seconds, weights, sizeDependent, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    split_ifs <;> push_cast [Nat.cast_sub this] <;> ring
  | stack i j =>
    simp only [Action.costOf, Action.weigh, seconds, weights, sizeDependent, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk]
    split_ifs <;> push_cast <;> ring

lemma weighed : Goes 503 47 11 sz table (Action.weigh weights)
    (0, 16740, 0, 0) (0, 46710, 25461, 18600) (0, 0, 10452, 0) where
  small := by decide +kernel
  start_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  route_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  finish_runs := .packed (by decide +kernel) (by decide +kernel) (by decide +kernel)
  one := by decide +kernel

lemma goes : Goes 503 47 11 sz table (Action.costOf sizeDependent) (seconds (0, 16740, 0, 0))
    (seconds (0, 46710, 25461, 18600)) (seconds (0, 0, 10452, 0)) :=
  weighed.map seconds seconds_weigh

/-! ### Traces -/

/-- Bases for the numbers that hold the polynomials. -/
abbrev w₁ : ℕ := 2 ^ 128
abbrev w₂ : ℕ := 2 ^ 4800

/-- The product of the cells of row `i`. -/
noncomputable def cells (i : ℕ) : ℕ[X] := if i < 8 then cell 4 ^ 9 * cell 5 ^ 2 else cell 4 ^ 10 * cell 5

def cellsVal (i x : ℕ) : ℕ :=
  if i < 8 then cellVal 4 x ^ 9 * cellVal 5 x ^ 2 else cellVal 4 x ^ 10 * cellVal 5 x

lemma cells_eval (i x : ℕ) : (cells i).eval x = cellsVal i x := by
  unfold cells cellsVal; split_ifs <;> simp [cell_eval]

lemma cells_eq (i : Fin 11) : ∏ j : Fin 11, cell (table i j) = cells i := by
  fin_cases i <;> simp [Fin.prod_univ_succ, table, cells] <;> ring

/-- The product of the row polynomials, at `x`. -/
def rowsAt (x : ℕ) : ℕ := rowVal 46 w₁ (cellsVal 0 w₁) x ^ 8 * rowVal 45 w₁ (cellsVal 8 w₁) x ^ 3

def rows : ℕ := rowsAt w₂

lemma rows_eval (x : ℕ) : (∏ i : Fin 11, rowPoly (sz i) (cells i).coeff).eval x = rowsAt x := by
  have small : ∀ i : Fin 11, (cells i).eval 1 < w₁ := fun i => by
    rw [← Nat.cast_one, Nat.cast_id, cells_eval]; revert i; decide +kernel
  rw [eval_prod, prod_congr rfl fun i _ => by rw [row_eval (small i), cells_eval]]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero]
  simp only [rowsAt, sz, cellsVal]
  norm_num
  ring

lemma total_eq_digit (J : ℕ) :
    total univ (weight (sizes 11 sz) fun i j : Fin 11 => table i j) J = J.factorial * digit w₂ rows J := by
  rw [gen_weight fits.row J]
  simp only [cells_eq]
  rw [coeff_eq (w := w₂), rows_eval]
  · rfl
  · rw [rows_eval]; decide +kernel

/-- Traces less 1 on `J` cards, rounded up, as `(J, want J, m, e)` for `m / 10 ^ e`. -/
def traces : List (ℕ × ℕ × ℕ × ℕ) := [
    (1, 558, 7534, 6), (2, 562, 1555, 5), (3, 565, 2405, 5), (4, 567, 3305, 5), (5, 568, 4257, 5),
    (6, 569, 5261, 5), (7, 570, 6319, 5), (8, 571, 7433, 5), (9, 572, 8604, 5), (10, 573, 9834, 5),
    (11, 574, 1113, 4), (12, 574, 1248, 4), (13, 575, 1390, 4), (14, 576, 1538, 4),
    (15, 576, 1693, 4), (16, 577, 1856, 4), (17, 577, 2025, 4), (18, 578, 2202, 4),
    (19, 578, 2387, 4), (20, 579, 2581, 4), (21, 579, 2782, 4), (22, 579, 2993, 4),
    (23, 580, 3212, 4), (24, 580, 3441, 4), (25, 581, 3680, 4), (26, 581, 3929, 4),
    (27, 581, 4188, 4), (28, 582, 4459, 4), (29, 582, 4741, 4), (30, 582, 5035, 4),
    (31, 583, 5342, 4), (32, 583, 5661, 4), (33, 583, 5994, 4), (34, 584, 6341, 4),
    (35, 584, 6703, 4), (36, 584, 7081, 4), (37, 585, 7474, 4), (38, 585, 7885, 4),
    (39, 585, 8313, 4), (40, 586, 8759, 4), (41, 586, 9225, 4), (42, 586, 9711, 4),
    (43, 587, 1022, 3), (44, 587, 1075, 3), (45, 587, 1130, 3), (46, 587, 1188, 3),
    (47, 588, 1248, 3), (48, 588, 1311, 3), (49, 588, 1377, 3), (50, 589, 1446, 3),
    (51, 589, 1518, 3), (52, 589, 1593, 3), (53, 589, 1671, 3), (54, 590, 1753, 3),
    (55, 590, 1839, 3), (56, 590, 1929, 3), (57, 590, 2023, 3), (58, 591, 2122, 3),
    (59, 591, 2225, 3), (60, 591, 2334, 3), (80, 597, 6105, 3), (100, 603, 1733, 2),
    (110, 606, 3074, 2), (120, 610, 5688, 2), (130, 614, 1105, 1), (140, 618, 2260, 1),
    (150, 622, 4892, 1), (160, 627, 1126, 0), (170, 632, 2760, 0), (180, 638, 7251, 0),
    (190, 644, 20524, 0), (200, 650, 63148, 0), (210, 657, 214577, 0), (220, 665, 829285, 0),
    (230, 674, 3819978, 0), (240, 684, 22093892, 0), (250, 696, 165370047, 0),
    (260, 709, 1609705785, 0), (280, 740, 339398569816, 0), (290, 757, 7315711630097, 0),
    (300, 777, 204023745398696, 0), (310, 797, 7326612389360459, 0),
    (330, 843, 19526976450536438930, 0), (340, 867, 1430966775890400519016, 0),
    (350, 894, 130980509482366390259651, 0), (360, 921, 14930343526400672152074688, 0),
    (370, 949, 2086502672312164869120138490, 0), (380, 979, 358009526901025004115374418814, 0),
    (400, 1042, 18480319316806723516369703071141105, 0),
    (410, 1075, 5534230460962231983481135955970511315, 0),
    (420, 1108, 1916123423266834031228770608010491581128, 0),
    (430, 1143, 797539370543717052189414140507048491350459, 0),
    (440, 1179, 369798460746684228395983982751097850121499315, 0),
    (450, 1215, 200575345862204486054062493031706739232040875537, 0),
    (460, 1252, 121439104033786745926119991434289717481414322646518, 0),
    (470, 1289, 74437285626994955307045971515580054566803429786422166, 0),
    (480, 1328, 59577980843043048936816064361289515109374187868394343057, 0),
    (490, 1363, 27871776936968640233568350621295499488408332028949209975994, 0),
    (500, 1406, 46580881896181558598193090869769654275573037579687147993760587, 0),
    (503, 1412, 144052911796235530315711567732878929660953370494802509019170889, 0)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (7534, 6), (1124, 6), (6826, 8), (3865, 9), (2307, 10), (1439, 11), (9593, 13),
    (6795, 14), (5042, 15), (3961, 16), (3308, 17), (2857, 18), (2590, 19), (2468, 20), (2406, 21),
    (2485, 22), (2604, 23), (2878, 24), (3246, 25), (3799, 26), (4641, 27), (5709, 28), (7382, 29),
    (9838, 30), (1324, 30), (1862, 31), (2734, 32), (4026, 33), (6086, 34), (9568, 35), (1563, 35),
    (2643, 36), (4409, 37), (7615, 38), (1362, 38), (2515, 39), (4801, 40), (9431, 41), (1823, 41),
    (3631, 42), (7450, 43), (1574, 43), (3421, 44), (7648, 45), (1740, 45), (3908, 46), (9013, 47),
    (2134, 47), (5180, 48), (1290, 48), (3293, 49), (8612, 50), (2202, 50), (5750, 51), (1537, 51),
    (4203, 52), (1176, 52), (3362, 53), (9830, 54)]

/-- Number of cards whose trace bounds `ev k`. -/
def viaLow : List ℕ := [
    0, 1, 40, 60, 80, 100, 110, 120, 120, 130, 140, 150, 150, 160, 160, 170, 170, 180, 180, 190,
    190, 200, 200, 200, 210, 210, 210, 210, 220, 220, 220, 220, 230, 230, 230, 230, 230, 230, 240,
    240, 240, 240, 240, 240, 240, 250, 250, 250, 250, 250, 250, 250, 250, 260, 260, 260, 260, 260,
    260, 260]

/-- The same for `k` in the tens. -/
def viaHigh : List ℕ := [
    0, 0, 0, 0, 0, 0, 260, 280, 290, 300, 310, 330, 340, 350, 360, 370, 380, 400, 410, 420, 430,
    450, 460, 490, 490, 480, 470, 450, 440, 430, 430, 420, 420, 340, 503, 480, 450, 420, 420, 420,
    420, 470, 470, 470, 470, 470, 480, 480, 490, 500, 503]

def evHigh : ℚ := 809 / 10 ^ 47

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 3 => 4282 / 10 ^ 5
  | 4 => 1070 / 10 ^ 6
  | 5 => 6196 / 10 ^ 8
  | _ => 1

lemma rates : Rates 503 11 sz table (traces.map (·.1)) (trOf traces) (evOf eigens)
    (viaOf 59 viaLow viaHigh) (wantOf traces) evHigh 59 173 far where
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
    | 5 => .inr (by decide +kernel)
    | 0 | 1 | 2 | _ + 6 => .inl le_rfl

/-! ### The plans -/

/-- Root mean square errors of `r` passes over `s` cards, rounded up: in full, and behind a route. -/
def pass : ℕ × ℕ → ℚ × ℚ
  | (45, 10) => (86187940 / 10 ^ 9, 18273712 / 10 ^ 9)
  | (45, 11) => (43038509 / 10 ^ 9, 7863334 / 10 ^ 9)
  | (45, 13) => (10755300 / 10 ^ 9, 1727401 / 10 ^ 9)
  | (45, 14) => (5377542 / 10 ^ 9, 843838 / 10 ^ 9)
  | (45, 17) => (672189 / 10 ^ 9, 103308 / 10 ^ 9)
  | (46, 10) => (89066341 / 10 ^ 9, 18914904 / 10 ^ 9)
  | (46, 11) => (44471879 / 10 ^ 9, 8096730 / 10 ^ 9)
  | (46, 13) => (11113188 / 10 ^ 9, 1769452 / 10 ^ 9)
  | (46, 14) => (5556475 / 10 ^ 9, 863506 / 10 ^ 9)
  | (46, 17) => (694555 / 10 ^ 9, 105618 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(45, 10), (45, 11), (45, 13), (45, 14), (45, 17), (46, 10), (46, 11), (46, 13), (46, 14), (46, 17)],
    Deviates x.1 (3 / 5) (pass x) x.2 := by
  simp only [Deviates, meanSq, allOrders, secondOrder, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- With piles of at most 47 cards and size-dependent prices: one legal script gets 503 cards within
`ε` of uniform in `U` seconds, and none takes less than `L` seconds. -/
def Between (ε L U : ℚ) : Prop :=
  (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 47 503 0 0 ∧ as.tv 503 0 0 ≤ ε ∧
    as.time sizeDependent 503 0 = U) ∧
  ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι),
    as.Plays 47 503 r r' → as.tv 503 r r' ≤ ε → L ≤ as.time sizeDependent 503 r

/-- Four routes. -/
def hundredth_plan : Script (Slot 11) :=
  script 11 sz table (fun _ => 13)
    [fun _ => 14, fun u => if u < 5 then 14 else 13, fun _ => 14, fun _ => 11]

theorem hundredth_reached : hundredth_plan.Plays 47 503 0 0 ∧ hundredth_plan.tv 503 0 0 ≤ ((1 / 100) : ℚ) ∧
    hundredth_plan.time sizeDependent 503 0 = 6614.34 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (fun _ hK => rates.mixes fits hK) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun _ => 13) (rs := [fun _ => 14, fun u => if u < 5 then 14 else 13, fun _ => 14, fun _ => 11])
    (by decide +kernel) (ε := 1 / 100) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem hundredth : Between (1 / 100) 624.9 6614.34 :=
  ⟨⟨_, _, hundredth_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_503' h hε⟩

/-- Five routes. -/
def thousandth_plan : Script (Slot 11) :=
  script 11 sz table (fun _ => 13)
    [fun _ => 14, fun _ => 17, fun _ => 17, fun _ => 14, fun u => if u < 6 then 11 else 10]

theorem thousandth_reached : thousandth_plan.Plays 47 503 0 0 ∧ thousandth_plan.tv 503 0 0 ≤ ((1 / 1000) : ℚ) ∧
    thousandth_plan.time sizeDependent 503 0 = 8451.08 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (fun _ hK => rates.mixes fits hK) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun _ => 13) (rs := [fun _ => 14, fun _ => 17, fun _ => 17, fun _ => 14, fun u => if u < 6 then 11 else 10])
    (by decide +kernel) (ε := 1 / 1000) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem thousandth : Between (1 / 1000) 649.5 8451.08 :=
  ⟨⟨_, _, thousandth_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_503 h hε⟩

end Shufflemath.HumanTime.FiveHundredThree
