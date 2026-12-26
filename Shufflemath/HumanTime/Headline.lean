module

public import Shufflemath.HumanTime.FourCuts
public import Shufflemath.HumanTime.Marks
public import Shufflemath.HumanTime.Mixing

@[expose] public section

/-!
# Lower bounds in seconds

Every legal script pays for its stacks and cuts (`Script.Plays.stacks_gt`, `Script.Plays.three_cuts`, `Script.Plays.four_cuts`) and for its
riffles (`Script.Plays.gaps_gt` or `Script.Plays.support`).  `counts_*` are these two counts, checked
on numbers and free of prices; `time_ge_*` price them: 500 cards within 1/1000 of uniform take at
least 421 s.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

variable {ι : Type*} [DecidableEq ι] [Fintype ι] [LT ι] [DecidableLT ι] {n cap : ℕ} {as : Script ι} {r r' : ι}

section prices

variable (h : as.Plays cap n r r')
include h

/-! ### Prices -/

/-- `ρ` seconds a riffle pass, `x` a cut, `y` a stack, `c` a carried packet, whatever the sizes. -/
def constant (ρ x y c : ℚ) : Profile := ⟨fun _ => ρ, fun _ _ => x, fun _ _ => y, fun _ => c⟩

/-- Three seconds a riffle pass, two a cut, two a stack; the price of carrying is free to choose. -/
abbrev reference (c : ℚ) : Profile := constant 3 2 2 c

omit h in
/-- Constant prices see a script only through four counts. -/
lemma time_constant (ρ x y c : ℚ) (as : Script ι) (D : ι → List (Option ℕ)) :
    as.total (Action.price (constant ρ x y c)) D = ρ * (as.total Action.passCount D : ℕ) +
      x * (as.total Action.cutCount D : ℕ) + y * (as.total Action.stackCount D : ℕ) +
      c * (as.total Action.carryCount D : ℕ) := by
  induction as generalizing D with
  | nil => simp [Script.total]
  | cons a as ih =>
    simp only [Script.total, ih]
    cases a <;> simp only [Action.price, constant, Action.passCount, Action.cutCount,
      Action.stackCount, Action.carryCount] <;> (try split_ifs) <;> push_cast <;> ring

omit h in
lemma gaps_le (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal cap D) :
    as.total Action.gapCount D ≤ (cap - 1) * as.total Action.passCount D := by
  induction as generalizing D with
  | nil => simp [Script.total]
  | cons a as ih =>
    have := ih _ h.2
    simp only [Script.total, mul_add]
    refine Nat.add_le_add ?_ this
    cases a with
    | riffle i => simpa [Action.gapCount, Action.passCount] using Nat.sub_le_sub_right h.1.2 1
    | cut i j k => simp [Action.gapCount]
    | stack i j => simp [Action.gapCount]

omit h in
lemma coins_le (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal cap D) :
    as.total Action.coinCount D ≤ cap * as.total Action.passCount D := by
  induction as generalizing D with
  | nil => simp [Script.total]
  | cons a as ih =>
    have := ih _ h.2
    simp only [Script.total, mul_add]
    refine Nat.add_le_add ?_ this
    cases a with
    | riffle i => simpa [Action.coinCount, Action.passCount] using h.1.2
    | cut i j k => simp [Action.coinCount]
    | stack i j => simp [Action.coinCount]

/-- A support count: `b` coins are too few to reach enough decks. -/
lemma Script.Plays.coins_gt {ε : ℚ} (hε : as.tv n r r' ≤ ε) (b : ℕ)
    (hb : (2 : ℚ) ^ b < (1 - ε) * n.factorial) : b < as.total Action.coinCount (newView n r) := by
  by_contra hle
  have h1 := h.support hε
  have h2 : (2 : ℝ) ^ as.total Action.coinCount (newView n r) ≤ 2 ^ b :=
    pow_le_pow_right₀ one_le_two (not_lt.mp hle)
  have h3 := (Rat.cast_lt (K := ℝ)).mpr hb
  push_cast at h3
  linarith

omit h in
/-- **Price-free.**  More than `c₀` cuts, and `b` bounds the passes: a cut stands for `ν + 2` gaps. -/
theorem Script.Plays.counts (h : as.Plays cap n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε) (hn : 0 < n)
    {c₀ : ℕ} (hc : c₀ < as.total Action.stackCount (newView n r)) (ν b : ℕ) (ms : List ℕ)
    (hb : allowance n ε ν ms + b < (ν + 2) * (n - 1 : ℕ)) :
    c₀ + 1 ≤ as.total Action.cutCount (newView n r) ∧ b < (cap - 1) *
      as.total Action.passCount (newView n r) + (ν + 2) * as.total Action.cutCount (newView n r) :=
  ⟨h.stacks_eq hn ▸ hc, (h.gaps_gt hn hε ν b ms hb).trans_le
    (Nat.add_le_add_right (gaps_le as _ h.legal) _)⟩

omit h in
/-- Counts at any constant prices; carrying only adds. -/
theorem Script.Plays.time_constant_ge (h : as.Plays cap n r r') (hn : 0 < n) {ρ x y c t : ℚ} (hc : 0 ≤ c)
    (ht : t ≤ ρ * (as.total Action.passCount (newView n r) : ℕ) +
      (x + y) * (as.total Action.cutCount (newView n r) : ℕ)) :
    t ≤ as.time (constant ρ x y c) n r := by
  rw [Script.time, time_constant, h.stacks_eq hn]
  have m0 : 0 ≤ c * (as.total Action.carryCount (newView n r) : ℕ) := by positivity
  linarith

omit h in
theorem Script.Plays.time_ge (h : as.Plays cap n r r') (hn : 0 < n) {c : ℚ} (c0 : 0 ≤ c) {t : ℕ}
    (ht : t ≤ 3 * as.total Action.passCount (newView n r) +
      4 * as.total Action.cutCount (newView n r)) : (t : ℚ) ≤ as.time (reference c) n r :=
  h.time_constant_ge hn c0 (by norm_num; exact_mod_cast ht)

omit h in
/-- `b` passes are too few to reach enough decks, so every script needs more, and it needs more
than `c₀` cuts. -/
theorem Script.Plays.needs (h : as.Plays cap n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε)
    (hn : 0 < n) {c₀ : ℕ} (hc : c₀ < as.total Action.stackCount (newView n r)) (b : ℕ)
    (hb : (2 : ℚ) ^ (cap * b) < (1 - ε) * n.factorial) :
    b + 1 ≤ as.total Action.passCount (newView n r) ∧
      c₀ + 1 ≤ as.total Action.cutCount (newView n r) := by
  have coins := h.coins_gt hε (cap * b) hb
  have := coins_le as (newView n r) h.legal
  exact ⟨lt_of_mul_lt_mul_left (coins.trans_le this) (Nat.zero_le _), h.stacks_eq hn ▸ hc⟩

omit h in
/-- **Any profile.**  If a riffle of `s` cards costs at least `ρ` per unit of `q`
(gaps or coins), a cut at least `x` and a stack at least `y`, so does the script. -/
lemma time_ge_linear (P : Profile) {ρ x y : ℚ} (q : Action ι → (ι → List (Option ℕ)) → ℕ)
    (hq : ∀ a D, (∀ i, a ≠ .riffle i) → q a D = 0)
    (hr : ∀ i D, 2 ≤ (D i).length → (D i).length ≤ cap →
      ρ * q (.riffle i) D ≤ P.riffle (D i).length)
    (hx : ∀ s k, 0 < k → k < s → x ≤ P.cut s k) (hy : ∀ a b, 0 < a → 0 < b → y ≤ P.stack a b)
    (hm : ∀ s, 0 ≤ P.move s)
    (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal cap D) :
    ρ * (as.total q D : ℕ) + x * (as.total Action.cutCount D : ℕ) +
      y * (as.total Action.stackCount D : ℕ) ≤ as.total (Action.price P) D := by
  induction as generalizing D with
  | nil => simp [Script.total]
  | cons a as ih =>
    have := ih _ h.2
    simp only [Script.total]
    push_cast
    have carry : ∀ (p : Prop) [Decidable p] s, 0 ≤ if p then P.move s else 0 := fun p _ s => by
      split_ifs <;> [exact hm s; exact le_rfl]
    cases a with
    | riffle i =>
      have := hr i D h.1.1 h.1.2
      simp only [Action.price, Action.cutCount, Action.stackCount, Nat.cast_zero]
      linarith
    | cut i j k =>
      have := hx _ _ h.1.2.2.1 h.1.2.2.2
      have := carry (Apart i j fun x => (D x).length) ((D i).length - k)
      simp only [Action.price, Action.cutCount, Action.stackCount, Nat.cast_zero, Nat.cast_one,
        hq (.cut i j k) D (by simp)]
      linarith
    | stack i j =>
      have := hy _ _ (List.length_pos_of_ne_nil h.1.2.1) (List.length_pos_of_ne_nil h.1.2.2)
      have := carry (Apart i j fun x => (D x).length) (D j).length
      simp only [Action.price, Action.cutCount, Action.stackCount, Nat.cast_zero, Nat.cast_one,
        hq (.stack i j) D (by simp)]
      linarith

/-- The planner's `size_dependent_example` profile (used with piles of at most 47). -/
def sizeDependent : Profile :=
  ⟨fun s => 1 + s / 10, fun s k => 2 + min (k : ℚ) (s - k) / 5, fun a b => 1 + (a + b) / 50,
    fun s => 1 + s / 30⟩

omit h in
lemma time_sizeDependent_of {ρ : ℚ} (q : Action ι → (ι → List (Option ℕ)) → ℕ)
    (hq : ∀ a D, (∀ i, a ≠ .riffle i) → q a D = 0)
    (hr : ∀ i D, 2 ≤ (D i).length → (D i).length ≤ 47 → ρ * q (.riffle i) D ≤ 1 + (D i).length / 10)
    (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal 47 D) :
    ρ * (as.total q D : ℕ) + 11 / 5 * (as.total Action.cutCount D : ℕ) +
        26 / 25 * (as.total Action.stackCount D : ℕ) ≤ as.total (Action.price sizeDependent) D := by
  have hx : ∀ s k : ℕ, 0 < k → k < s → (11 / 5 : ℚ) ≤ sizeDependent.cut s k := by
    intro s k h0 h1
    have a : (1 : ℚ) ≤ k := by exact_mod_cast h0
    have b : (k : ℚ) + 1 ≤ s := by exact_mod_cast h1
    have := le_min a (show (1 : ℚ) ≤ s - k by linarith)
    simp only [sizeDependent]; linarith
  have hy : ∀ a b : ℕ, 0 < a → 0 < b → (26 / 25 : ℚ) ≤ sizeDependent.stack a b := by
    intro a b h0 h1
    have a1 : (1 : ℚ) ≤ a := by exact_mod_cast h0
    have b1 : (1 : ℚ) ≤ b := by exact_mod_cast h1
    simp only [sizeDependent]; linarith
  have hm : ∀ s : ℕ, 0 ≤ sizeDependent.move s := fun s => by simp only [sizeDependent]; positivity
  exact time_ge_linear _ q hq hr hx hy hm as D h

omit h in
lemma time_sizeDependent (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal 47 D) :
    57 / 460 * (as.total Action.gapCount D : ℕ) + 11 / 5 * (as.total Action.cutCount D : ℕ) +
        26 / 25 * (as.total Action.stackCount D : ℕ) ≤ as.total (Action.price sizeDependent) D := by
  refine time_sizeDependent_of Action.gapCount (fun a D ha => ?_) (fun i D h2 hc => ?_) as D h
  · cases a <;> simp_all [Action.gapCount]
  · have : ((D i).length : ℚ) ≤ 47 := by exact_mod_cast hc
    simp only [Action.gapCount, Nat.cast_sub (show 1 ≤ (D i).length by omega)]
    push_cast; linarith

omit h in
lemma time_sizeDependent_coins (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal 47 D) :
    57 / 470 * (as.total Action.coinCount D : ℕ) + 11 / 5 * (as.total Action.cutCount D : ℕ) +
        26 / 25 * (as.total Action.stackCount D : ℕ) ≤ as.total (Action.price sizeDependent) D := by
  refine time_sizeDependent_of Action.coinCount (fun a D ha => ?_) (fun i D h2 hc => ?_) as D h
  · cases a <;> simp_all [Action.coinCount]
  · have : ((D i).length : ℚ) ≤ 47 := by exact_mod_cast hc
    simp only [Action.coinCount]
    linarith

end prices

/-! ### Headline instances

`counts_N` is for 1/1000, `counts_N'` for 1/100 and `needs_N` for 1/3 and less. -/

theorem needs_52 (h : as.Plays 50 52 r r') (hε : as.tv 52 r r' ≤ (1 / 3 : ℚ)) :
    5 ≤ as.total Action.passCount (newView 52 r) ∧ 2 ≤ as.total Action.cutCount (newView 52 r) :=
  h.needs hε (by norm_num) (h.stacks_eq (by norm_num) ▸ h.two_cuts (by norm_num) (by norm_num) hε (by norm_num)) 4
    (by decide +kernel)

theorem time_ge_third_52 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 52 r r')
    (hε : as.tv 52 r r' ≤ (1 / 3 : ℚ)) : 23 ≤ as.time (reference c) 52 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 23) (by have := needs_52 h hε; omega)

theorem needs_99 (h : as.Plays 50 99 r r') (hε : as.tv 99 r r' ≤ (1 / 3 : ℚ)) :
    11 ≤ as.total Action.passCount (newView 99 r) ∧ 4 ≤ as.total Action.cutCount (newView 99 r) :=
  h.needs hε (by norm_num) (h.stacks_eq (by norm_num) ▸ h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 10
    (by decide +kernel)

theorem time_ge_third_99 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 99 r r')
    (hε : as.tv 99 r r' ≤ (1 / 3 : ℚ)) : 49 ≤ as.time (reference c) 99 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 49) (by have := needs_99 h hε; omega)

theorem needs_100 (h : as.Plays 50 100 r r') (hε : as.tv 100 r r' ≤ (1 / 3 : ℚ)) :
    11 ≤ as.total Action.passCount (newView 100 r) ∧ 4 ≤ as.total Action.cutCount (newView 100 r) :=
  h.needs hε (by norm_num) (h.stacks_eq (by norm_num) ▸ h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 10
    (by decide +kernel)

theorem time_ge_third_100 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 100 r r')
    (hε : as.tv 100 r r' ≤ (1 / 3 : ℚ)) : 49 ≤ as.time (reference c) 100 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 49) (by have := needs_100 h hε; omega)

theorem counts_52 (h : as.Plays 50 52 r r') (hε : as.tv 52 r r' ≤ (1 / 100 : ℚ)) :
    3 ≤ as.total Action.cutCount (newView 52 r) ∧ 278 < 49 *
      as.total Action.passCount (newView 52 r) + 7 * as.total Action.cutCount (newView 52 r) :=
  h.counts hε (by norm_num) (h.stacks_eq (by norm_num) ▸
    h.three_cuts (by norm_num) (by norm_num) hε (by norm_num)) 5 278 [51, 35, 22, 14, 10, 7] (by decide +kernel)

theorem time_ge_52 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 52 r r')
    (hε : as.tv 52 r r' ≤ (1 / 100 : ℚ)) : 30 ≤ as.time (reference c) 52 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 30) (by have := counts_52 h hε; omega)

theorem counts_99 (h : as.Plays 50 99 r r') (hε : as.tv 99 r r' ≤ (1 / 1000 : ℚ)) :
    4 ≤ as.total Action.cutCount (newView 99 r) ∧ 649 < 49 *
      as.total Action.passCount (newView 99 r) + 8 * as.total Action.cutCount (newView 99 r) :=
  h.counts hε (by norm_num) (h.stacks_eq (by norm_num) ▸
    h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 6 649 [98, 66, 40, 25, 17, 13, 11] (by decide +kernel)

theorem time_ge_99 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 99 r r')
    (hε : as.tv 99 r r' ≤ (1 / 1000 : ℚ)) : 55 ≤ as.time (reference c) 99 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 55) (by have := counts_99 h hε; omega)

theorem counts_99' (h : as.Plays 50 99 r r') (hε : as.tv 99 r r' ≤ (1 / 100 : ℚ)) :
    4 ≤ as.total Action.cutCount (newView 99 r) ∧ 624 < 49 *
      as.total Action.passCount (newView 99 r) + 8 * as.total Action.cutCount (newView 99 r) :=
  h.counts hε (by norm_num) (h.stacks_eq (by norm_num) ▸
    h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 6 624 [98, 62, 37, 22, 14, 9, 7] (by decide +kernel)

theorem time_ge_99' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 99 r r')
    (hε : as.tv 99 r r' ≤ (1 / 100 : ℚ)) : 55 ≤ as.time (reference c) 99 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 55) (by have := counts_99' h hε; omega)

theorem counts_100 (h : as.Plays 50 100 r r') (hε : as.tv 100 r r' ≤ (1 / 1000 : ℚ)) :
    4 ≤ as.total Action.cutCount (newView 100 r) ∧ 657 < 49 *
      as.total Action.passCount (newView 100 r) + 8 * as.total Action.cutCount (newView 100 r) :=
  h.counts hε (by norm_num) (h.stacks_eq (by norm_num) ▸
    h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 6 657 [99, 66, 40, 25, 17, 13, 11] (by decide +kernel)

theorem time_ge_100 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 100 r r')
    (hε : as.tv 100 r r' ≤ (1 / 1000 : ℚ)) : 55 ≤ as.time (reference c) 100 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 55) (by have := counts_100 h hε; omega)

theorem counts_100' (h : as.Plays 50 100 r r') (hε : as.tv 100 r r' ≤ (1 / 100 : ℚ)) :
    4 ≤ as.total Action.cutCount (newView 100 r) ∧ 631 < 49 *
      as.total Action.passCount (newView 100 r) + 8 * as.total Action.cutCount (newView 100 r) :=
  h.counts hε (by norm_num) (h.stacks_eq (by norm_num) ▸
    h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 6 631 [99, 63, 37, 22, 14, 10, 7] (by decide +kernel)

theorem time_ge_100' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 100 r r')
    (hε : as.tv 100 r r' ≤ (1 / 100 : ℚ)) : 55 ≤ as.time (reference c) 100 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 55) (by have := counts_100' h hε; omega)

theorem counts_200 (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 1000 : ℚ)) :
    11 ≤ as.total Action.cutCount (newView 200 r) ∧ 1523 < 49 *
      as.total Action.passCount (newView 200 r) + 9 * as.total Action.cutCount (newView 200 r) :=
  h.counts hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 10 2
    (by norm_num) (by decide +kernel)) 7 1523 [199, 125, 73, 42, 26, 17, 13, 11] (by decide +kernel)

theorem time_ge_200 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r')
    (hε : as.tv 200 r r' ≤ (1 / 1000 : ℚ)) : 134 ≤ as.time (reference c) 200 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 134) (by
    have := counts_200 h hε
    rcases lt_trichotomy (as.total Action.passCount (newView 200 r)) 29 with _ | _ | _ <;> omega)

theorem counts_200' (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 100 : ℚ)) :
    11 ≤ as.total Action.cutCount (newView 200 r) ∧ 1460 < 49 *
      as.total Action.passCount (newView 200 r) + 9 * as.total Action.cutCount (newView 200 r) :=
  h.counts hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 10 3
    (by norm_num) (by decide +kernel)) 7 1460 [199, 122, 69, 39, 23, 14, 10, 7] (by decide +kernel)

theorem time_ge_200' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r')
    (hε : as.tv 200 r r' ≤ (1 / 100 : ℚ)) : 128 ≤ as.time (reference c) 200 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 128) (by have := counts_200' h hε; omega)

theorem counts_500 (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 1000 : ℚ)) :
    43 ≤ as.total Action.cutCount (newView 500 r) ∧ 4452 < 49 *
      as.total Action.passCount (newView 500 r) + 10 * as.total Action.cutCount (newView 500 r) :=
  h.counts hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 42 2
    (by norm_num) (by decide +kernel)) 8 4452 [499, 300, 169, 93, 52, 31, 20, 14, 11] (by decide +kernel)

theorem time_ge_500 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 1000 : ℚ)) : 421 ≤ as.time (reference c) 500 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 421) (by
    have := counts_500 h hε
    rcases lt_trichotomy (as.total Action.passCount (newView 500 r)) 82 with _ | _ | _ <;> omega)

theorem counts_500' (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 100 : ℚ)) :
    42 ≤ as.total Action.cutCount (newView 500 r) ∧ 4271 < 49 *
      as.total Action.passCount (newView 500 r) + 10 * as.total Action.cutCount (newView 500 r) :=
  h.counts hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 41 6
    (by norm_num) (by decide +kernel)) 8 4271 [499, 297, 166, 90, 49, 27, 16, 11, 8] (by decide +kernel)

theorem time_ge_500' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 100 : ℚ)) : 405 ≤ as.time (reference c) 500 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 405) (by have := counts_500' h hε; omega)

theorem counts_1000 (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 1000 : ℚ)) :
    106 ≤ as.total Action.cutCount (newView 1000 r) ∧ 9909 < 49 *
      as.total Action.passCount (newView 1000 r) + 11 * as.total Action.cutCount (newView 1000 r) :=
  h.counts hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 105 2
    (by norm_num) (by decide +kernel)) 9 9909 [999, 593, 330, 178, 96, 53, 31, 20, 14, 11] (by decide +kernel)

theorem time_ge_1000 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 1000 : ℚ)) : 961 ≤ as.time (reference c) 1000 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 961) (by have := counts_1000 h hε; omega)

/-- 1000 cards within 1/100 of uniform: here the reachable decks count for more. -/
theorem needs_1000' (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 100 : ℚ)) :
    171 ≤ as.total Action.passCount (newView 1000 r) ∧ 105 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    104 11 (by norm_num) (by decide +kernel)) 170 (by decide +kernel)

theorem time_ge_1000' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 100 : ℚ)) : 933 ≤ as.time (reference c) 1000 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 933) (by have := needs_1000' h hε; omega)

/-- 503 cards, piles of at most 47, size-dependent prices. -/
theorem time_ge_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 1000 : ℚ)) :
    649.5 ≤ as.time sizeDependent 503 r := by
  have cuts := h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 46 2
    (by norm_num) (by decide +kernel)
  have gaps := h.gaps_gt (by norm_num) hε 8 4482 [502, 302, 170, 94, 52, 31, 20, 14, 11] (by decide +kernel)
  have := time_sizeDependent as (newView 503 r) h.legal
  rw [h.stacks_eq (by norm_num)] at this cuts
  rw [Script.time]
  have c1 : (47 : ℚ) ≤ (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have g1 : (4483 : ℚ) ≤ (as.total Action.gapCount (newView 503 r) : ℕ) +
    10 * (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast gaps
  linarith

/-- 503 cards, piles of at most 47, size-dependent prices. -/
theorem time_ge_503' (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 100 : ℚ)) :
    624.9 ≤ as.time sizeDependent 503 r := by
  have cuts := h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 45 7
    (by norm_num) (by decide +kernel)
  have gaps := h.gaps_gt (by norm_num) hε 8 4300 [502, 299, 167, 90, 49, 27, 16, 11, 8] (by decide +kernel)
  have := time_sizeDependent as (newView 503 r) h.legal
  rw [h.stacks_eq (by norm_num)] at this cuts
  rw [Script.time]
  have c1 : (46 : ℚ) ≤ (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have g1 : (4301 : ℚ) ≤ (as.total Action.gapCount (newView 503 r) : ℕ) +
    10 * (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast gaps
  linarith

/-! 200 and more cards within 1/3 and 1/10: the cuts from the entropy of the split, the riffles from the number of orders. -/

theorem needs_third_200 (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 3 : ℚ)) :
    25 ≤ as.total Action.passCount (newView 200 r) ∧ 4 ≤ as.total Action.cutCount (newView 200 r) :=
  h.needs hε (by norm_num) (h.stacks_eq (by norm_num) ▸ h.four_cuts (by norm_num) (by norm_num) hε (by norm_num)) 24
    (by decide +kernel)

theorem time_ge_third_200 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r')
    (hε : as.tv 200 r r' ≤ (1 / 3 : ℚ)) : 91 ≤ as.time (reference c) 200 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 91) (by have := needs_third_200 h hε; omega)

theorem needs_tenth_200 (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 10 : ℚ)) :
    25 ≤ as.total Action.passCount (newView 200 r) ∧ 10 ≤ as.total Action.cutCount (newView 200 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    9 21 (by norm_num) (by decide +kernel)) 24 (by decide +kernel)

theorem time_ge_tenth_200 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r')
    (hε : as.tv 200 r r' ≤ (1 / 10 : ℚ)) : 115 ≤ as.time (reference c) 200 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 115) (by have := needs_tenth_200 h hε; omega)

theorem needs_third_500 (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 3 : ℚ)) :
    76 ≤ as.total Action.passCount (newView 500 r) ∧ 18 ≤ as.total Action.cutCount (newView 500 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    17 168 (by norm_num) (by decide +kernel)) 75 (by decide +kernel)

theorem time_ge_third_500 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 3 : ℚ)) : 300 ≤ as.time (reference c) 500 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 300) (by have := needs_third_500 h hε; omega)

theorem needs_tenth_500 (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 10 : ℚ)) :
    76 ≤ as.total Action.passCount (newView 500 r) ∧ 37 ≤ as.total Action.cutCount (newView 500 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    36 51 (by norm_num) (by decide +kernel)) 75 (by decide +kernel)

theorem time_ge_tenth_500 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 10 : ℚ)) : 376 ≤ as.time (reference c) 500 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 376) (by have := needs_tenth_500 h hε; omega)

theorem needs_third_1000 (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 3 : ℚ)) :
    171 ≤ as.total Action.passCount (newView 1000 r) ∧ 50 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    49 335 (by norm_num) (by decide +kernel)) 170 (by decide +kernel)

theorem time_ge_third_1000 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 3 : ℚ)) : 713 ≤ as.time (reference c) 1000 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 713) (by have := needs_third_1000 h hε; omega)

theorem needs_tenth_1000 (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 10 : ℚ)) :
    171 ≤ as.total Action.passCount (newView 1000 r) ∧ 92 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    91 101 (by norm_num) (by decide +kernel)) 170 (by decide +kernel)

theorem time_ge_tenth_1000 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 10 : ℚ)) : 881 ≤ as.time (reference c) 1000 r :=
  mod_cast h.time_ge (by norm_num) c0 (t := 881) (by have := needs_tenth_1000 h hε; omega)

theorem needs_third_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 3 : ℚ)) :
    81 ≤ as.total Action.passCount (newView 503 r) ∧ 20 ≤ as.total Action.cutCount (newView 503 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    19 169 (by norm_num) (by decide +kernel)) 80 (by decide +kernel)

theorem time_ge_third_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 3 : ℚ)) :
    524.9 ≤ as.time sizeDependent 503 r := by
  have cuts := (needs_third_503 h hε).2
  have coins := h.coins_gt hε 3793 (by decide +kernel)
  have := time_sizeDependent_coins as (newView 503 r) h.legal
  rw [h.stacks_eq (by norm_num)] at this
  rw [Script.time]
  have c1 : (20 : ℚ) ≤ (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have g1 : (3794 : ℚ) ≤ (as.total Action.coinCount (newView 503 r) : ℕ) := by exact_mod_cast coins
  linarith

theorem needs_tenth_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 10 : ℚ)) :
    81 ≤ as.total Action.passCount (newView 503 r) ∧ 41 ≤ as.total Action.cutCount (newView 503 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    40 52 (by norm_num) (by decide +kernel)) 80 (by decide +kernel)

theorem time_ge_tenth_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 10 : ℚ)) :
    593 ≤ as.time sizeDependent 503 r := by
  have cuts := (needs_tenth_503 h hε).2
  have coins := h.coins_gt hε 3794 (by decide +kernel)
  have := time_sizeDependent_coins as (newView 503 r) h.legal
  rw [h.stacks_eq (by norm_num)] at this
  rw [Script.time]
  have c1 : (41 : ℚ) ≤ (as.total Action.cutCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have g1 : (3795 : ℚ) ≤ (as.total Action.coinCount (newView 503 r) : ℕ) := by exact_mod_cast coins
  linarith

end Shufflemath.HumanTime
