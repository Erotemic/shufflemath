module

public import Shufflemath.HumanTime.Mixing

@[expose] public section

/-!
# Lower bounds in seconds

Every legal script pays for its stacks and cuts (`Script.Plays.stacks_gt`) and for its
riffles (`Script.Plays.bits` or `Script.Plays.support`).  Each headline theorem is these
two counts, checked on numbers: 500 cards within 1/1000 of uniform take at least 400 s.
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

/-- A rational inequality on numbers turns `bits` into a count of gaps and cuts. -/
lemma Script.Plays.count_ge (hn : 0 < n) {ε : ℚ} (hε : as.tv n r r' ≤ ε) (K b : ℕ)
    (hb : (1 + (2 ^ K - 1) * (1 / n + ε)) ^ (n - 1) * 2 ^ b < (2 : ℚ) ^ (K * (n - 1))) :
    b < as.total Action.gapCount (newView n r) + K * as.total Action.cutCount (newView n r) := by
  by_contra hle
  have := h.bits hn hε K
  have q : (0 : ℝ) ≤ 1 + (2 ^ K - 1) * (1 / n + ε) := by
    have : (0 : ℝ) ≤ as.tv n r r' := by unfold Script.tv; positivity
    have : (0 : ℝ) ≤ 1 / n + ε := by have := this.trans hε; positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (M₀ := ℝ) one_le_two (n := K))) this]
  have hb' : (1 + (2 ^ K - 1) * (1 / n + (ε : ℝ))) ^ (n - 1) * 2 ^ b < (2 : ℝ) ^ (K * (n - 1)) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hb
    push_cast at this
    exact this
  refine absurd (this.trans ?_) (not_le.mpr hb')
  gcongr
  · norm_num
  · omega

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
/-- **Reference profile, piles of at most 50.**  At least `c₀` cuts, and one charge `K`
with its bit count `b`, give a time bound by a check over the number of cuts. -/
theorem Script.Plays.time_ge (h : as.Plays 50 n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε)
    (hn : 0 < n) {c₀ : ℕ} (hc : c₀ < as.total Action.stackCount (newView n r)) {c : ℚ} (c0 : 0 ≤ c) (K b t : ℕ)
    (hb : (1 + (2 ^ K - 1) * (1 / n + ε)) ^ (n - 1) * 2 ^ b < (2 : ℚ) ^ (K * (n - 1)))
    (ht : ∀ p c : ℕ, c₀ < c → b < 49 * p + K * c → t ≤ 3 * p + 4 * c) :
    (t : ℚ) ≤ as.time (reference c) n r := by
  have bits := h.count_ge hn hε K b hb
  have gaps := gaps_le as (newView n r) h.legal
  rw [← h.stacks_eq hn] at bits
  have := ht (as.total Action.passCount (newView n r)) _ hc (by omega)
  rw [Script.time, time_constant, ← h.stacks_eq hn]
  have m0 : 0 ≤ c * (as.total Action.carryCount (newView n r) : ℕ) := by positivity
  have : (t : ℚ) ≤ 3 * (as.total Action.passCount (newView n r) : ℕ) +
    4 * (as.total Action.stackCount (newView n r) : ℕ) := by exact_mod_cast this
  linarith

omit h in
/-- **Price-free.**  `b` passes are too few to reach enough decks, so every script needs more, and
it needs more than `c₀` cuts. -/
theorem Script.Plays.needs (h : as.Plays cap n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε)
    (hn : 0 < n) {c₀ : ℕ} (hc : c₀ < as.total Action.stackCount (newView n r)) (b : ℕ)
    (hb : (2 : ℚ) ^ (cap * b) < (1 - ε) * n.factorial) :
    b + 1 ≤ as.total Action.passCount (newView n r) ∧
      c₀ + 1 ≤ as.total Action.cutCount (newView n r) := by
  have coins := h.coins_gt hε (cap * b) hb
  have := coins_le as (newView n r) h.legal
  exact ⟨lt_of_mul_lt_mul_left (coins.trans_le this) (Nat.zero_le _), h.stacks_eq hn ▸ hc⟩

omit h in
/-- What counts mean for the time, whatever the constant prices. -/
theorem Script.Plays.time_constant_ge (h : as.Plays cap n r r') (hn : 0 < n) {R C : ℕ}
    (hR : R ≤ as.total Action.passCount (newView n r))
    (hC : C ≤ as.total Action.cutCount (newView n r)) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hc : 0 ≤ c) : ρ * R + (x + y) * C ≤ as.time (constant ρ x y c) n r := by
  have hR : (R : ℚ) ≤ (as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast hR
  have hC : (C : ℚ) ≤ (as.total Action.cutCount (newView n r) : ℕ) := by exact_mod_cast hC
  have m0 : 0 ≤ c * (as.total Action.carryCount (newView n r) : ℕ) := by positivity
  rw [Script.time, time_constant, h.stacks_eq hn]
  nlinarith [mul_le_mul_of_nonneg_left hR hρ, mul_le_mul_of_nonneg_left hC (add_nonneg hx hy)]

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
lemma time_sizeDependent (as : Script ι) (D : ι → List (Option ℕ)) (h : as.Legal 47 D) :
    57 / 460 * (as.total Action.gapCount D : ℕ) + 11 / 5 * (as.total Action.cutCount D : ℕ) +
        26 / 25 * (as.total Action.stackCount D : ℕ) ≤ as.total (Action.price sizeDependent) D ∧
      57 / 470 * (as.total Action.coinCount D : ℕ) + 11 / 5 * (as.total Action.cutCount D : ℕ) +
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
  constructor
  · refine time_ge_linear _ Action.gapCount (fun a D ha => ?_) (fun i D h2 hc => ?_) hx hy hm as D h
    · cases a <;> simp_all [Action.gapCount]
    · have : ((D i).length : ℚ) ≤ 47 := by exact_mod_cast hc
      simp only [Action.gapCount, sizeDependent, Nat.cast_sub (show 1 ≤ (D i).length by omega)]
      push_cast; linarith
  · refine time_ge_linear _ Action.coinCount (fun a D ha => ?_) (fun i D h2 hc => ?_) hx hy hm as D h
    · cases a <;> simp_all [Action.coinCount]
    · have : ((D i).length : ℚ) ≤ 47 := by exact_mod_cast hc
      simp only [Action.coinCount, sizeDependent]
      linarith

end prices

/-! ### Headline instances -/

theorem time_ge_52 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 52 r r') (hε : as.tv 52 r r' ≤ (1 / 100 : ℚ)) :
    22 ≤ as.time (reference c) 52 r :=
  mod_cast h.time_ge hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 0 2
    (by norm_num) (by decide +kernel))
    c0 9 255 22 (by decide +kernel)
    (by intro p c _ _; by_contra; have : c ≤ 6 := by omega
        interval_cases c <;> omega)

theorem time_ge_99 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 99 r r') (hε : as.tv 99 r r' ≤ (1 / 1000 : ℚ)) :
    51 ≤ as.time (reference c) 99 r :=
  mod_cast h.time_ge hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 2 2
    (by norm_num) (by decide +kernel))
    c0 10 624 51 (by decide +kernel)
    (by intro p c _ _; by_contra; have : c ≤ 13 := by omega
        interval_cases c <;> omega)

theorem time_ge_100 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 100 r r') (hε : as.tv 100 r r' ≤ (1 / 1000 : ℚ)) :
    51 ≤ as.time (reference c) 100 r :=
  mod_cast h.time_ge hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 2 2
    (by norm_num) (by decide +kernel))
    c0 9 621 51 (by decide +kernel)
    (by intro p c _ _; by_contra; have : c ≤ 13 := by omega
        interval_cases c <;> omega)

theorem time_ge_200 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 1000 : ℚ)) :
    128 ≤ as.time (reference c) 200 r :=
  mod_cast h.time_ge hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 10 2
    (by norm_num) (by decide +kernel))
    c0 11 1446 128 (by decide +kernel)
    (by intro p c _ _; by_contra; have : c ≤ 32 := by omega
        interval_cases c <;> omega)

/-- 99 cards within 1/100 of uniform: passes and cuts that every script needs. -/
theorem needs_99' (h : as.Plays 50 99 r r') (hε : as.tv 99 r r' ≤ (1 / 100 : ℚ)) :
    11 ≤ as.total Action.passCount (newView 99 r) ∧ 3 ≤ as.total Action.cutCount (newView 99 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    2 2 (by norm_num) (by decide +kernel)) 10 (by decide +kernel)

theorem time_ge_99' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 99 r r')
    (hε : as.tv 99 r r' ≤ (1 / 100 : ℚ)) : 45 ≤ as.time (reference c) 99 r := by
  have := h.time_constant_ge (by norm_num) (needs_99' h hε).1 (needs_99' h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 100 cards within 1/100 of uniform: passes and cuts that every script needs. -/
theorem needs_100' (h : as.Plays 50 100 r r') (hε : as.tv 100 r r' ≤ (1 / 100 : ℚ)) :
    11 ≤ as.total Action.passCount (newView 100 r) ∧ 3 ≤ as.total Action.cutCount (newView 100 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    2 2 (by norm_num) (by decide +kernel)) 10 (by decide +kernel)

theorem time_ge_100' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 100 r r')
    (hε : as.tv 100 r r' ≤ (1 / 100 : ℚ)) : 45 ≤ as.time (reference c) 100 r := by
  have := h.time_constant_ge (by norm_num) (needs_100' h hε).1 (needs_100' h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 200 cards within 1/100 of uniform: passes and cuts that every script needs. -/
theorem needs_200' (h : as.Plays 50 200 r r') (hε : as.tv 200 r r' ≤ (1 / 100 : ℚ)) :
    25 ≤ as.total Action.passCount (newView 200 r) ∧ 11 ≤ as.total Action.cutCount (newView 200 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    10 3 (by norm_num) (by decide +kernel)) 24 (by decide +kernel)

theorem time_ge_200' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 200 r r')
    (hε : as.tv 200 r r' ≤ (1 / 100 : ℚ)) : 119 ≤ as.time (reference c) 200 r := by
  have := h.time_constant_ge (by norm_num) (needs_200' h hε).1 (needs_200' h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 500 cards within 1/1000 of uniform: passes and cuts that every script needs. -/
theorem needs_500 (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 1000 : ℚ)) :
    76 ≤ as.total Action.passCount (newView 500 r) ∧ 43 ≤ as.total Action.cutCount (newView 500 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    42 2 (by norm_num) (by decide +kernel)) 75 (by decide +kernel)

theorem time_ge_500 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 1000 : ℚ)) : 400 ≤ as.time (reference c) 500 r := by
  have := h.time_constant_ge (by norm_num) (needs_500 h hε).1 (needs_500 h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 500 cards within 1/100 of uniform: passes and cuts that every script needs. -/
theorem needs_500' (h : as.Plays 50 500 r r') (hε : as.tv 500 r r' ≤ (1 / 100 : ℚ)) :
    76 ≤ as.total Action.passCount (newView 500 r) ∧ 42 ≤ as.total Action.cutCount (newView 500 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    41 6 (by norm_num) (by decide +kernel)) 75 (by decide +kernel)

theorem time_ge_500' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 500 r r')
    (hε : as.tv 500 r r' ≤ (1 / 100 : ℚ)) : 396 ≤ as.time (reference c) 500 r := by
  have := h.time_constant_ge (by norm_num) (needs_500' h hε).1 (needs_500' h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 1000 cards within 1/1000 of uniform: passes and cuts that every script needs. -/
theorem needs_1000 (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 1000 : ℚ)) :
    171 ≤ as.total Action.passCount (newView 1000 r) ∧ 106 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    105 2 (by norm_num) (by decide +kernel)) 170 (by decide +kernel)

theorem time_ge_1000 {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 1000 : ℚ)) : 937 ≤ as.time (reference c) 1000 r := by
  have := h.time_constant_ge (by norm_num) (needs_1000 h hε).1 (needs_1000 h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 1000 cards within 1/100 of uniform: passes and cuts that every script needs. -/
theorem needs_1000' (h : as.Plays 50 1000 r r') (hε : as.tv 1000 r r' ≤ (1 / 100 : ℚ)) :
    171 ≤ as.total Action.passCount (newView 1000 r) ∧ 105 ≤ as.total Action.cutCount (newView 1000 r) :=
  h.needs hε (by norm_num) (h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num)
    104 11 (by norm_num) (by decide +kernel)) 170 (by decide +kernel)

theorem time_ge_1000' {c : ℚ} (c0 : 0 ≤ c) (h : as.Plays 50 1000 r r')
    (hε : as.tv 1000 r r' ≤ (1 / 100 : ℚ)) : 933 ≤ as.time (reference c) 1000 r := by
  have := h.time_constant_ge (by norm_num) (needs_1000' h hε).1 (needs_1000' h hε).2
    (ρ := 3) (x := 2) (y := 2) (by norm_num) (by norm_num) (by norm_num) c0
  norm_num at this; exact this

/-- 503 cards, piles of at most 47, size-dependent prices. -/
theorem time_ge_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 1000 : ℚ)) :
    612.5 ≤ as.time sizeDependent 503 r := by
  have cuts := h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 46 2
    (by norm_num) (by decide +kernel)
  have coins := h.coins_gt hε 3794 (by decide +kernel)
  have := (time_sizeDependent as (newView 503 r) h.legal).2
  rw [← h.stacks_eq (by norm_num)] at this
  rw [Script.time]
  have c1 : (47 : ℚ) ≤ (as.total Action.stackCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have b1 : (3795 : ℚ) ≤ (as.total Action.coinCount (newView 503 r) : ℕ) := by exact_mod_cast coins
  linarith

/-- 503 cards, piles of at most 47, size-dependent prices. -/
theorem time_ge_503' (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 100 : ℚ)) :
    609.2 ≤ as.time sizeDependent 503 r := by
  have cuts := h.stacks_gt (by norm_num) (by norm_num) hε (by norm_num) (by norm_num) 45 7
    (by norm_num) (by decide +kernel)
  have coins := h.coins_gt hε 3794 (by decide +kernel)
  have := (time_sizeDependent as (newView 503 r) h.legal).2
  rw [← h.stacks_eq (by norm_num)] at this
  rw [Script.time]
  have c1 : (46 : ℚ) ≤ (as.total Action.stackCount (newView 503 r) : ℕ) := by exact_mod_cast cuts
  have b1 : (3795 : ℚ) ≤ (as.total Action.coinCount (newView 503 r) : ℕ) := by exact_mod_cast coins
  linarith

end Shufflemath.HumanTime
