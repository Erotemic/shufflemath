module

public import Shufflemath.HumanTime.Tables
public import Shufflemath.HumanTime.ManySlices
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# 200 cards in four piles, both directions

Four piles of 50 and routes by a symmetric table of 12s and 13s.  `mixes` is the mixing rate of
the ideal chain: 2.3e-3 after three routes and 4.4e-5 after four.  It uses the traces of one
round on statistics of up to 8 cards (`trace_low`), the eigenvalues these force (`low_ok`),
and the trace of everything for the rest (`high_ok`).  `hundredth` and `thousandth` are the
two-sided theorems; `behind` lets riffle errors behind a route cancel.
-/

namespace Shufflemath.HumanTime.FourPiles

open FiniteDeck Finset Polynomial

abbrev sizes : Fin 4 → ℕ := fun _ => 50

def table (i j : ℕ) : ℕ := if decide (i < 2) = decide (j < 2) then 13 else 12

def who (x : Fin 16) : Option (Fin 4) := if h : (x : ℕ) < 4 then some ⟨x, h⟩ else none

def slot : Fin 4 → Fin 16 := Fin.castLE (by decide)

def start : Script (Fin 16) := onSlots 15 [.cut 0 1 50, .cut 1 2 50, .cut 2 3 50]

def route : Script (Fin 16) := onSlots 15 (tableRoute 4 table)

def finish : Script (Fin 16) := onSlots 15 [.stack 0 1, .stack 0 2, .stack 0 3]

/-- Where the card now at position `i` was before the route. -/
def source (i : ℕ) : ℕ :=
  ((List.finRange 4).flatMap fun u => route.move (laid sizes who id) (slot u)).getD i 0

theorem exists_deals : ∃ K : Deck 200, (∀ i < 200, card K i = source i) ∧
    Deals 200 sizes who slot 0 0 start route finish K := by
  obtain ⟨K, hK⟩ := exists_shift (N := 200) (k := source) (by decide +kernel) (by decide +kernel)
  refine ⟨K, hK, ⟨(by decide : ∀ x u, who x = some u ↔ x = slot u), by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩⟩
  rw [laid_congr (by decide) hK]
  decide +kernel

/-! ### Traces -/

def pile (x : Fin 200) : Fin 4 := ⟨x / 50, by omega⟩

abbrev T (i j : Fin 4) : ℕ := table i j

lemma cap_eq (v : Fin 4) : prefixCap 4 sizes v = 50 * v := by revert v; decide

lemma pile_posn (v : Fin 4) (j : Fin (sizes v)) :
    pile (posn (n := sizes) (N := 200) (by decide) v j) = v := by
  apply Fin.ext
  have lt : (j : ℕ) < 50 := j.isLt
  simp only [pile, posn, cap_eq]
  omega

/-- Bases for the numbers that hold the polynomials. -/
abbrev w₁ : ℕ := 2 ^ 256
abbrev w₂ : ℕ := 2 ^ 2048

/-- Product of the cells of a row, at `w₁`. -/
def cells : ℕ := (cellVal 13 w₁ * cellVal 12 w₁) ^ 2

/-- The fourth power of the row polynomial, at `w₂`. -/
def rows : ℕ := rowVal 50 w₁ cells w₂ ^ 4

lemma cells_eq (i : Fin 4) : ∏ j, cell (T i j) = (cell 13 * cell 12) ^ 2 := by
  fin_cases i <;> simp [Fin.prod_univ_four, T, table] <;> ring

lemma total_eq_digit (J : ℕ) :
    total univ (weight 50 T) J = J.factorial * digit w₂ rows J := by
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
def evHigh : ℚ := 603 / 10 ^ 11

/-- Number of cards whose trace bounds `ev k`. -/
def best : ℕ → ℕ
  | 1 => 1 | 2 => 34 | 3 => 69 | 4 => 88 | 5 => 100 | 6 => 108 | 7 => 114 | _ => 119

lemma tr_ok : ∀ J ∈ [1, 2, 3, 4, 5, 6, 7, 8, 34, 69, 88, 100, 108, 114, 119, 200],
    ((J.factorial * digit w₂ rows J : ℕ) : ℚ) / (Nat.factorial 50 : ℚ) ^ 8 - 1 ≤ tr J := by
  decide +kernel

lemma low_ok : ∀ k ∈ Icc 1 8, k ≤ best k ∧
    tr (best k) * overlapQ 200 (best k) k ≤ ev k * (best k).choose k := by decide +kernel

/-- How many cards of `k` are not fixed. -/
def loose (k : ℕ) : ℕ := min k (200 - k)

lemma high_ok : ∀ k ∈ Icc 9 150, 0 < (200 - (k - loose k)).choose (loose k) ∧
    tr 200 * overlapQ (200 - (k - loose k)) (200 - (k - loose k)) (loose k) ≤
      evHigh * (200 - (k - loose k)).choose (loose k) := by decide +kernel

/-- Distances of the ideal chain, rounded up. -/
def far : ℕ → ℚ
  | 3 => 2297 / 10 ^ 6
  | 4 => 44 / 10 ^ 6
  | _ => 1

lemma sum_ok : ∀ k ∈ [3, 4], ∑ j ∈ Icc 1 8, (Nat.choose 200 j : ℚ) * (ev j ^ (k - 1) * tr j) +
    evHigh ^ (k - 1) * tr 200 ≤ (2 * far k) ^ 2 := by decide +kernel

section

variable {K : Deck 200} (hK : ∀ i < 200, card K i = source i)
include hK

lemma apply_eq (x : Fin 200) : (K x : ℕ) = source x := by
  have := hK x x.isLt
  simpa [card] using this

lemma involution : K * K = 1 := by
  have twice : ∀ i : Fin 200, source (source i) = i := by decide +kernel
  ext x
  rw [Equiv.Perm.mul_apply, apply_eq hK, apply_eq hK, twice]; rfl

lemma pairs (i j : Fin 4) : room (fun x => (pile (K x), pile x)) (i, j) = T i j := by
  have e : ∀ i j : Fin 4, #(univ.filter fun x : Fin 200 => source x / 50 = i ∧ (x : ℕ) / 50 = j) =
      T i j := by decide +kernel
  rw [← e, room]
  refine congrArg Finset.card (filter_congr fun x _ => ?_)
  simp [Prod.ext_iff, Fin.ext_iff, pile, apply_eq hK]

lemma trace_ok (S : Finset (Fin 200))
    (h : #S ∈ [1, 2, 3, 4, 5, 6, 7, 8, 34, 69, 88, 100, 108, 114, 119, 200]) :
    TraceLe (round pile K) S (tr #S : ℚ) := by
  intro s
  refine (trace_table (T := T) (s := 50) (involution hK) (by decide +kernel) (pairs hK) (by decide) 0 S
    s).trans ?_
  rw [total_eq_digit]
  have := (Rat.cast_le (K := ℝ)).mpr (tr_ok _ h)
  push_cast at this ⊢
  exact this

lemma low_bound (a : ℝ) (S : Finset (Fin 200)) (hS : #S ∈ Icc 1 8)
    (ne : Module.End.eigenspace (round pile K) a ⊓ cleans S ≠ ⊥) : a ^ 2 ≤ (ev #S : ℚ) := by
  obtain ⟨le, num⟩ := low_ok _ hS
  obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 200))) (n := best #S) (by
    rw [card_univ, Fintype.card_fin]; unfold best; split <;> norm_num)
  have mem : #J ∈ [1, 2, 3, 4, 5, 6, 7, 8, 34, 69, 88, 100, 108, 114, 119, 200] := by
    rw [hJ]; unfold best; split <;> decide
  have b := (round_fair (involution hK)).eigen_low (by rw [hJ]; exact le) (trace_ok hK J mem) ne
  rw [hJ, overlap_cast] at b
  have num := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at num
  exact le_of_mul_le_mul_right (b.trans num) (Nat.cast_pos.mpr (Nat.choose_pos le))

lemma high_bound (a : ℝ) (S : Finset (Fin 200)) (hS : 8 < #S)
    (ne : Module.End.eigenspace (round pile K) a ⊓ cleans S ≠ ⊥) : a ^ 2 ≤ (evHigh : ℚ) := by
  by_cases a0 : a = 0
  · rw [a0]; norm_num [evHigh]
  by_cases h : #S ≤ 150
  · obtain ⟨pos, num⟩ := high_ok #S (mem_Icc.mpr ⟨hS, h⟩)
    have all := trace_ok hK univ (by rw [card_univ, Fintype.card_fin]; decide)
    rw [card_univ, Fintype.card_fin] at all
    have b := (round_fair (involution hK)).eigen_high (q := loose #S) (min_le_left _ _) (by omega) all ne
    rw [overlap_cast] at b
    have num := (Rat.cast_le (K := ℝ)).mpr num
    push_cast at num
    exact le_of_mul_le_mul_right (b.trans num) (Nat.cast_pos.mpr pos)
  · -- a round forgets such statistics
    exfalso
    obtain ⟨g, ⟨hg, hc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have ev := Module.End.mem_eigenspace_iff.mp hg
    have col : Coloured pile g := by
      have : g = a⁻¹ • round pile K g := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
      intro π hπ σ
      rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured K g π hπ]
    have r : room pile 0 = 50 := by decide +kernel
    exact g0 (clean_coloured hc col 0 (by rw [r]; omega))

theorem mixes : Mixes (n := sizes) (N := 200) (by decide) K far := by
  have key : ∀ k ∈ [3, 4], Real.sqrt (powers (round_fair (u := pile) (involution hK)).symmetric
      (2 * k)) / 2 ≤ (far k : ℚ) := by
    intro k hk
    have k1 : k - 1 + 1 = k := by
      have : 3 ≤ k := by simp at hk; omega
      omega
    have b := (round_fair (u := pile) (involution hK)).modes_le (t := fun j => (tr j : ℚ))
      (c := fun j => (ev j : ℚ)) (cH := (evHigh : ℚ)) 8 (k - 1)
      (fun j => by
        have : 0 ≤ ev j := by unfold ev; split <;> norm_num
        exact_mod_cast this)
      (by norm_num [evHigh])
      (fun S hS => trace_ok hK S (by
        obtain ⟨h1, h2⟩ := mem_Icc.mp hS
        interval_cases #S <;> decide))
      (trace_ok hK univ (by rw [card_univ, Fintype.card_fin]; decide)) (low_bound hK) (high_bound hK)
    rw [k1, card_univ, Fintype.card_fin] at b
    have num := (Rat.cast_le (K := ℝ)).mpr (sum_ok k hk)
    push_cast at num
    have f0 : 0 ≤ far k := by unfold far; split <;> norm_num
    have f0 : (0 : ℝ) ≤ (far k : ℚ) := by exact_mod_cast f0
    have := Real.sqrt_le_iff.mpr ⟨by linarith, b.trans num⟩
    linarith
  refine mixes_of_round (u := pile) _ ?_ (involution hK) fun k => ?_
  · exact pile_posn
  · match k with
    | 3 => exact .inr ⟨by norm_num, key 3 (by decide)⟩
    | 4 => exact .inr ⟨by norm_num, key 4 (by decide)⟩
    | 0 | 1 | 2 | _ + 5 => exact .inl le_rfl

/-- Slices of 12 and 13 cards: the junctions have deviation at most 1/4. -/
lemma behind : Behind (n := sizes) (N := 200) (by decide) K (slicedSum sizes (1 / 4)) := by
  refine sliced_phase (u := pile) _ pile_posn K (by decide) (by norm_num) fun v => ?_
  have o : origin (n := sizes) (N := 200) (by decide) K pile v =
      fun j : Fin 50 => (⟨source (50 * v + j) / 50 % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) := by
    funext j
    apply Fin.ext
    have at' : (posn (n := sizes) (N := 200) (by decide) v j : ℕ) = 50 * v + j :=
      congrArg (· + (j : ℕ)) (cap_eq v)
    have lt : (K (posn (n := sizes) (N := 200) (by decide) v j) : ℕ) < 200 := (K _).isLt
    simp only [origin, pile]
    rw [apply_eq hK, at'] at lt ⊢
    omega
  rw [o]
  clear o
  revert v
  decide +kernel

end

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

/-- Passes over the four piles in one phase. -/
abbrev Phase := Fin 4 → ℕ

def err (r : Phase) : ℚ × ℚ := (∑ u, (pass50 (r u)).1, ∑ u, (pass50 (r u)).2)

/-- The script with phases `r`, `rs`. -/
def script (r : Phase) (rs : List Phase) : Script (Fin 16) :=
  start ++ deals slot route finish r rs

lemma far_above : Above far far := fun n =>
  ⟨by unfold far; split <;> norm_num, .inl le_rfl⟩

attribute [local irreducible] rifflePassTV slicedTV in
theorem reach {r : Phase} {rs : List Phase} {ε U : ℚ} (l l' : List Phase) (split : r :: rs = l ++ l')
    (mem : ∀ r ∈ l ++ l', ∀ u, r u ∈ [11, 13, 15, 16, 17])
    (h : (script r rs).Plays 50 200 0 0) (tv : planTV far (l.map fun r => (err r).1) (l'.map err) ≤ ε)
    (time : (script r rs).time reference 200 0 = U) :
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays 50 200 0 0 ∧ as.tv 200 0 0 ≤ ε ∧
      as.time reference 200 0 = U := by
  obtain ⟨K, hK, D⟩ := exists_deals
  refine ⟨15, _, h, (D.tv_le (by decide) (by decide) (mixes hK) (behind hK) l l' split h).trans
    (Rat.cast_le.mpr (le_trans ?_ tv)), time⟩
  refine planTV_mono (q := far) (Q := far) (e := sweepTV sizes) (e' := slicedSum sizes (1 / 4))
    (E := err) far_above le_rfl l l' rfl fun r hr => ?_
  have sum : sweepTV sizes r = ∑ u, rifflePassTV 50 (r u) := (Fin.sum_univ_def _).symm
  have sum' : slicedSum sizes (1 / 4) r = ∑ u, slicedTV 50 (1 / 4) (r u) := (Fin.sum_univ_def _).symm
  have ok := fun u => pass50_ok _ (mem r hr u)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sum]; exact Finset.sum_nonneg fun u _ => pass_nonneg (by norm_num) _
  · rw [sum]; exact Finset.sum_le_sum fun u _ => (ok u).1
  · rw [sum']; exact Finset.sum_nonneg fun u _ => sliced_nonneg _ (by norm_num) _
  · rw [sum']; exact Finset.sum_le_sum fun u _ => (ok u).2

/-- Three routes. -/
theorem hundredth : Between 200 (1 / 100) 119 816 :=
  ⟨reach (r := ![16, 16, 16, 16]) (rs := [![13, 13, 13, 13], ![13, 13, 13, 13], ![13, 13, 13, 13]])
    [] [![16, 16, 16, 16], ![13, 13, 13, 13], ![13, 13, 13, 13], ![13, 13, 13, 13]] rfl (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel),
    fun _ _ _ _ _ _ h hε => time_ge_200' h hε⟩

/-- Four routes. -/
theorem thousandth : Between 200 (1 / 1000) 128 1110 :=
  ⟨reach (r := ![17, 17, 17, 17])
    (rs := [![15, 16, 16, 16], ![15, 16, 16, 16], ![16, 16, 16, 16], ![11, 11, 11, 11]])
    [![17, 17, 17, 17]]
    [![15, 16, 16, 16], ![15, 16, 16, 16], ![16, 16, 16, 16], ![11, 11, 11, 11]] rfl (by decide)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel),
    fun _ _ _ _ _ _ h hε => time_ge_200 h hε⟩

end Shufflemath.HumanTime.FourPiles
