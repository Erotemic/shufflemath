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

/-- Traces less 1 on `J` cards, rounded up, as `(J, m, e)` for `m / 10 ^ e`. -/
def traces : List (ℕ × ℕ × ℕ) := [
    (1, 7534, 6), (40, 8759, 4), (60, 2334, 3), (80, 6105, 3), (100, 1733, 2), (110, 3074, 2),
    (120, 5688, 2), (130, 1105, 1), (140, 2260, 1), (150, 4892, 1), (160, 1126, 0), (170, 2760, 0),
    (180, 7251, 0), (190, 20524, 0), (200, 63148, 0), (210, 214577, 0), (220, 829285, 0),
    (230, 3819978, 0), (240, 22093892, 0), (250, 165370047, 0), (260, 1609705785, 0),
    (270, 20442639827, 0), (280, 339398569816, 0), (290, 7315711630097, 0),
    (300, 204023745398696, 0), (310, 7326612389360459, 0), (320, 335471741599502309, 0),
    (330, 19526976450536438930, 0), (340, 1430966775890400519016, 0),
    (350, 130980509482366390259651, 0), (360, 14930343526400672152074688, 0),
    (370, 2086502672312164869120138490, 0), (380, 358009526901025004115374418814, 0),
    (400, 18480319316806723516369703071141105, 0), (410, 5534230460962231983481135955970511315, 0),
    (420, 1916123423266834031228770608010491581128, 0),
    (430, 797539370543717052189414140507048491350459, 0),
    (450, 200575345862204486054062493031706739232040875537, 0),
    (460, 121439104033786745926119991434289717481414322646518, 0),
    (470, 74437285626994955307045971515580054566803429786422166, 0),
    (480, 59577980843043048936816064361289515109374187868394343057, 0),
    (490, 27871776936968640233568350621295499488408332028949209975994, 0),
    (503, 144052911796235530315711567732878929660953370494802509019170889, 0)]

/-- Squared eigenvalues of clean statistics of `k` cards, rounded up. -/
def eigens : List (ℕ × ℕ) := [
    (0, 0), (7534, 6), (1124, 6), (6826, 8), (3865, 9), (2307, 10), (1439, 11), (9593, 13),
    (6795, 14), (5042, 15), (3961, 16), (3308, 17), (2857, 18), (2590, 19), (2468, 20), (2406, 21),
    (2485, 22), (2604, 23), (2878, 24), (3246, 25), (3799, 26), (4641, 27), (5709, 28), (7382, 29),
    (9838, 30), (1324, 30), (1862, 31), (2734, 32), (4026, 33), (6086, 34), (9568, 35), (1563, 35),
    (2643, 36), (4409, 37), (7615, 38), (1362, 38), (2515, 39), (4801, 40), (9431, 41), (1823, 41),
    (3631, 42), (7450, 43), (1574, 43), (3421, 44), (7648, 45), (1740, 45), (3908, 46), (9013, 47),
    (2134, 47), (5180, 48), (1290, 48), (3293, 49), (8612, 50), (2202, 50), (5750, 51), (1537, 51),
    (4203, 52), (1176, 52), (3362, 53), (9830, 54), (2888, 54), (8396, 55), (2494, 55), (7561, 56),
    (2341, 56), (7393, 57), (2383, 57), (7835, 58), (2572, 58), (8379, 59), (2784, 59), (9421, 60),
    (3250, 60), (1142, 60), (4087, 61), (1490, 61), (5418, 62), (1952, 62), (7157, 63), (2671, 63),
    (1014, 63), (3915, 64), (1538, 64), (6146, 65), (2469, 65), (9729, 66), (3897, 66), (1587, 66),
    (6564, 67), (2760, 67), (1179, 67), (5114, 68), (2255, 68), (9666, 69), (4194, 69), (1848, 69),
    (8260, 70), (3750, 70), (1728, 70), (8081, 71), (3836, 71), (1797, 71), (8383, 72), (3968, 72),
    (1905, 72), (9273, 73), (4580, 73), (2294, 73), (1165, 73), (5963, 74)]

/-- Number of cards whose trace bounds `ev k`. -/
def viaLow : List ℕ := [
    0, 1, 40, 60, 80, 100, 110, 120, 120, 130, 140, 150, 150, 160, 160, 170, 170, 180, 180, 190,
    190, 200, 200, 200, 210, 210, 210, 210, 220, 220, 220, 220, 230, 230, 230, 230, 230, 230, 240,
    240, 240, 240, 240, 240, 240, 250, 250, 250, 250, 250, 250, 250, 250, 260, 260, 260, 260, 260,
    260, 260, 270, 270, 270, 270, 270, 270, 270, 270, 280, 280, 280, 280, 280, 280, 280, 280, 290,
    290, 290, 290, 290, 290, 290, 290, 300, 300, 300, 300, 300, 300, 300, 300, 300, 310, 310, 310,
    310, 310, 310, 310, 310, 320, 320, 320, 320, 320, 320, 320, 320, 330]

/-- The same for `k` in the tens. -/
def viaHigh : List ℕ := [
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 330, 340, 350, 360, 370, 380, 400, 410, 420, 430, 450, 460,
    490, 490, 480, 470, 450, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503, 503,
    503, 503, 503, 503, 503, 503, 503, 503, 503]

def evHigh : ℚ := 555 / 10 ^ 71

/-- Better bounds for one, two and three cards. -/
def top : ℕ → ℚ
  | 1 => 2525 / 10 ^ 6
  | 2 => 7042 / 10 ^ 7
  | 3 => 5371 / 10 ^ 8
  | k => evOf eigens k

/-- A pile keeps to four cards for each pile of 46, up to `52 / 23` cards in all. -/
lemma sharp : ∀ k ∈ Icc 1 109, evOf eigens k ≤ top k ∨
    ∃ α β g m, Shrinks 11 sz table k α β g m ∧ β k ^ 2 ≤ top k := by
  intro k _
  match k with
  | 1 => exact .inr ⟨fun _ => 2 / 23, fun b => if b = 0 then 1 else 52 / 1035, 52 / 23, 45,
      ⟨by decide +kernel, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  | 2 => exact .inr ⟨fun _ => 2 / 23, fun b => if b = 0 then 1 else if b = 1 then 75 / 1012 else 13588 / 512072, 52 / 23, 44,
      ⟨by decide +kernel, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  | 3 => exact .inr ⟨fun _ => 2 / 23,
      fun b => if b = 0 then 1 else if b = 1 then 98 / 989 else
        if b = 2 then 50590 / 978121 else 7089092 / 967361669, 52 / 23, 43,
      ⟨by decide +kernel, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  | 0 | _ + 4 => exact .inl le_rfl

/-- The mixing rate; the numbers are from `dev/human_shuffle_planner/pile_numbers.py`. -/
def far : ℕ → ℚ
  | 2 => 2484 / 10 ^ 4
  | 3 => 4971 / 10 ^ 6
  | 4 => 1665 / 10 ^ 7
  | 5 => 6873 / 10 ^ 9
  | _ => 1

lemma traces_ok : ∀ J ∈ traces.map (·.1), (total univ (weight (sizes 11 sz) fun i j : Fin 11 => table i j) J : ℚ) /
    orders (sizes 11 sz) - 1 ≤ trOf traces J := by
  intro J hJ
  rw [total_eq_digit]
  revert J
  decide +kernel

lemma rates : Rates 503 11 1 (traces.map (·.1)) (trOf traces) (evOf eigens) top
    (viaOf 109 viaLow viaHigh) 100 evHigh 109 223 far where
  piles := by norm_num
  all := by decide +kernel
  via_ok := by decide +kernel
  few := by decide +kernel
  high0 := by norm_num [evHigh]
  mid := by decide +kernel
  hooks := by decide +kernel
  tail := by decide +kernel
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
  | (45, 10) => (86187941 / 10 ^ 9, 18273713 / 10 ^ 9)
  | (45, 11) => (43038510 / 10 ^ 9, 7863335 / 10 ^ 9)
  | (45, 12) => (21512330 / 10 ^ 9, 3613721 / 10 ^ 9)
  | (45, 13) => (10755301 / 10 ^ 9, 1727402 / 10 ^ 9)
  | (45, 14) => (5377542 / 10 ^ 9, 843838 / 10 ^ 9)
  | (45, 16) => (1344377 / 10 ^ 9, 207236 / 10 ^ 9)
  | (45, 17) => (672189 / 10 ^ 9, 103308 / 10 ^ 9)
  | (46, 10) => (89066342 / 10 ^ 9, 18914905 / 10 ^ 9)
  | (46, 11) => (44471880 / 10 ^ 9, 8096731 / 10 ^ 9)
  | (46, 12) => (22228288 / 10 ^ 9, 3708682 / 10 ^ 9)
  | (46, 13) => (11113189 / 10 ^ 9, 1769453 / 10 ^ 9)
  | (46, 14) => (5556475 / 10 ^ 9, 863506 / 10 ^ 9)
  | (46, 16) => (1389110 / 10 ^ 9, 211898 / 10 ^ 9)
  | (46, 17) => (694555 / 10 ^ 9, 105618 / 10 ^ 9)
  | _ => (1, 1)

lemma pass_ok : ∀ x ∈ [(45, 10), (45, 11), (45, 12), (45, 13), (45, 14), (45, 16), (45, 17), (46, 10), (46, 11), (46, 12), (46, 13), (46, 14), (46, 16), (46, 17)],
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

/-- Two routes. -/
def third_plan : Script (Slot 11) :=
  script 11 sz table (fun u => if u < 9 then 13 else 12)
    [fun _ => 10, fun _ => 10]

theorem third_reached : third_plan.Plays 47 503 0 0 ∧ third_plan.tv 503 0 0 ≤ ((1 / 3) : ℚ) ∧
    third_plan.time sizeDependent 503 0 = 3403.46 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (rates.mixes fits traces_ok sharp) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun u => if u < 9 then 13 else 12) (rs := [fun _ => 10, fun _ => 10])
    (by decide +kernel) (ε := 1 / 3) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem third : Between (1 / 3) 618.88 3403.46 :=
  ⟨⟨_, _, third_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_third_503 h hε⟩

/-- Three routes. -/
def tenth_plan : Script (Slot 11) :=
  script 11 sz table (fun _ => 12)
    [fun u => if u < 9 then 11 else 10, fun _ => 10, fun _ => 10]

theorem tenth_reached : tenth_plan.Plays 47 503 0 0 ∧ tenth_plan.tv 503 0 0 ≤ ((1 / 10) : ℚ) ∧
    tenth_plan.time sizeDependent 503 0 = 4621.60 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (rates.mixes fits traces_ok sharp) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun _ => 12) (rs := [fun u => if u < 9 then 11 else 10, fun _ => 10, fun _ => 10])
    (by decide +kernel) (ε := 1 / 10) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem tenth : Between (1 / 10) 619 4621.60 :=
  ⟨⟨_, _, tenth_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_tenth_503 h hε⟩

/-- Three routes. -/
def hundredth_plan : Script (Slot 11) :=
  script 11 sz table (fun _ => 16)
    [fun _ => 14, fun _ => 14, fun u => if u < 8 then 14 else 13]

theorem hundredth_reached : hundredth_plan.Plays 47 503 0 0 ∧ hundredth_plan.tv 503 0 0 ≤ ((1 / 100) : ℚ) ∧
    hundredth_plan.time sizeDependent 503 0 = 5535.60 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (rates.mixes fits traces_ok sharp) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun _ => 16) (rs := [fun _ => 14, fun _ => 14, fun u => if u < 8 then 14 else 13])
    (by decide +kernel) (ε := 1 / 100) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem hundredth : Between (1 / 100) 630.99 5535.60 :=
  ⟨⟨_, _, hundredth_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_503' h hε⟩

/-- Four routes. -/
def thousandth_plan : Script (Slot 11) :=
  script 11 sz table (fun _ => 14)
    [fun _ => 16, fun _ => 17, fun _ => 16, fun u => if u < 7 then 12 else 11]

theorem thousandth_reached : thousandth_plan.Plays 47 503 0 0 ∧ thousandth_plan.tv 503 0 0 ≤ ((1 / 1000) : ℚ) ∧
    thousandth_plan.time sizeDependent 503 0 = 7177.24 := by
  obtain ⟨h, tv, time⟩ := fits.plan goes (Script.price_lens sizeDependent)
    (rates.mixes fits traces_ok sharp) (c := 10 / 3) (by norm_num) pass_ok
    (r := fun _ => 14) (rs := [fun _ => 16, fun _ => 17, fun _ => 16, fun u => if u < 7 then 12 else 11])
    (by decide +kernel) (ε := 1 / 1000) (by decide +kernel)
  exact ⟨h, tv, time.trans (by decide +kernel)⟩

theorem thousandth : Between (1 / 1000) 653.54 7177.24 :=
  ⟨⟨_, _, thousandth_reached⟩, fun _ _ _ _ _ _ h hε => time_ge_503 h hε⟩

end Shufflemath.HumanTime.FiveHundredThree
