module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Tactic

@[expose] public section

/-!
# Entropy of a split, and of a list of labels

`ent p = ∑ p log (P / p)` with `P = ∑ p`.  It is superadditive (`ent_add`), and
pooling several `p`s gains at most the entropy of their masses (`ent_sum_le`).
`joins x` counts the places where a list of labels changes, and `mass_entropy_le`
bounds the entropy of the label counts by it.
-/

namespace Shufflemath.HumanTime

open Real Finset

variable {C κ : Type*}

/-! ### Entropy -/

lemma negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have h1 := log_le_log hx (by linarith : x ≤ x + y)
  have h2 := log_le_log hy (by linarith : y ≤ x + y)
  simp only [negMulLog]
  nlinarith

lemma negMulLog_sum_le (A : Finset κ) {a : κ → ℝ} (h : ∀ l, 0 ≤ a l) :
    negMulLog (∑ l ∈ A, a l) ≤ ∑ l ∈ A, negMulLog (a l) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert l A hl ih =>
    rw [sum_insert hl, sum_insert hl]
    exact (negMulLog_add_le (h l) (sum_nonneg fun _ _ => h _)).trans (add_le_add_right ih _)

/-- `p log (P / p) + q log (Q / q) ≤ (p + q) log ((P + Q) / (p + q))`. -/
lemma log_sum {p q P Q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hP : p ≤ P) (hQ : q ≤ Q) :
    (negMulLog p + p * log P) + (negMulLog q + q * log Q) ≤
      negMulLog (p + q) + (p + q) * log (P + Q) := by
  have key : ∀ {p P : ℝ}, 0 ≤ p → p ≤ P → ∀ {s S : ℝ}, p ≤ s → P ≤ S → s ≤ S →
      negMulLog p + p * log P ≤ p * log S - p * log s + (P * s / S - p) := by
    intro p P hp hP s S hs hS hsS
    rcases hp.eq_or_lt with rfl | hp
    · have : 0 ≤ P * s / S := div_nonneg (mul_nonneg hP hs) (hs.trans hsS)
      simpa using this
    have hP0 := hp.trans_le hP
    have hs0 := hp.trans_le hs
    have hS0 := hP0.trans_le hS
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (show 0 < P * s / (S * p) by positivity)) hp.le
    rw [log_div (by positivity) (by positivity), log_mul hP0.ne' hs0.ne',
      log_mul hS0.ne' hp.ne'] at this
    have e : p * (P * s / (S * p) - 1) = P * s / S - p := by field_simp
    rw [e] at this
    simp only [negMulLog]; linarith
  have h1 := key hp hP (s := p + q) (S := P + Q) (by linarith) (by linarith) (by linarith)
  have h2 := key hq hQ (s := p + q) (S := P + Q) (by linarith) (by linarith) (by linarith)
  have e : P * (p + q) / (P + Q) + Q * (p + q) / (P + Q) = p + q := by
    rcases (add_nonneg (hp.trans hP) (hq.trans hQ)).eq_or_lt with h | h
    · rw [← h]; simp; linarith
    · field_simp
  simp only [negMulLog] at *
  linarith

variable (s : Finset C)

noncomputable def ent (p : C → ℝ) : ℝ := ∑ c ∈ s, negMulLog (p c) - negMulLog (∑ c ∈ s, p c)

variable {s}

lemma ent_eq (p : C → ℝ) :
    ent s p = ∑ c ∈ s, (negMulLog (p c) + p c * log (∑ c ∈ s, p c)) := by
  rw [ent, sum_add_distrib, ← sum_mul, negMulLog]; ring

lemma ent_add {p q : C → ℝ} (hp : ∀ c, 0 ≤ p c) (hq : ∀ c, 0 ≤ q c) :
    ent s p + ent s q ≤ ent s (fun c => p c + q c) := by
  simp only [ent_eq, sum_add_distrib (f := p), ← sum_add_distrib (f := fun c => negMulLog _ + _)]
  exact sum_le_sum fun c hc => log_sum (hp c) (hq c) (single_le_sum (fun c _ => hp c) hc)
    (single_le_sum (fun c _ => hq c) hc)

lemma ent_zero : ent s (fun _ => 0) = 0 := by simp [ent]

lemma sum_ent_le (A : Finset κ) {a : κ → C → ℝ} (h : ∀ l c, 0 ≤ a l c) :
    ∑ l ∈ A, ent s (a l) ≤ ent s (fun c => ∑ l ∈ A, a l c) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [ent_zero]
  | insert l A hl ih =>
    simp only [sum_insert hl]
    exact (add_le_add_right ih _).trans (ent_add (h l) fun c => sum_nonneg fun _ _ => h _ c)

/-- Pooling gains at most the entropy of the masses. -/
lemma ent_sum_le (A : Finset κ) {a : κ → C → ℝ} (h : ∀ l c, 0 ≤ a l c) :
    ent s (fun c => ∑ l ∈ A, a l c) ≤ ∑ l ∈ A, ent s (a l) +
      (∑ l ∈ A, negMulLog (∑ c ∈ s, a l c) - negMulLog (∑ l ∈ A, ∑ c ∈ s, a l c)) := by
  have := sum_le_sum fun c (_ : c ∈ s) => negMulLog_sum_le A (h · c)
  rw [sum_comm] at this
  simp only [ent, sum_sub_distrib]
  rw [sum_comm (s := s) (t := A) (f := fun c l => a l c)]
  linarith

/-! ### Labels -/

/-- `inl c`: card `c`, never riffled.  `inr t`: riffled, together with the other `inr t`. -/
abbrev Label := ℕ ⊕ ℕ

/-- Unriffled cards count as one stretch. -/
def coarse : Label → Option ℕ := Sum.elim (fun _ => none) some

def joins : List Label → ℕ
  | a :: b :: x => (if coarse a = coarse b then 0 else 1) + joins (b :: x)
  | _ => 0

def fresh (x : List Label) : ℕ := x.countP Sum.isLeft

lemma joins_append_le (x y : List Label) : joins (x ++ y) ≤ joins x + joins y + 1 := by
  induction x with
  | nil => simp [joins]
  | cons a x ih =>
    cases x with
    | nil => cases y with
      | nil => simp [joins]
      | cons b y => simp only [List.cons_append, List.nil_append, joins]; split <;> omega
    | cons b x => simp only [List.cons_append, joins] at ih ⊢; omega

lemma le_joins_append (x y : List Label) : joins x + joins y ≤ joins (x ++ y) := by
  induction x with
  | nil => simp [joins]
  | cons a x ih =>
    cases x with
    | nil => cases y with
      | nil => simp [joins]
      | cons b y => simp only [List.cons_append, List.nil_append, joins]; omega
    | cons b x => simp only [List.cons_append, joins] at ih ⊢; omega

lemma joins_replicate (m : ℕ) (a : Label) : joins (List.replicate m a) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => cases m with
    | zero => rfl
    | succ m => simpa [List.replicate_succ, joins] using ih

lemma card_coarse_le (x : List Label) : (x.map coarse).toFinset.card ≤ joins x + 1 := by
  induction x with
  | nil => simp
  | cons a x ih =>
    cases x with
    | nil => simp
    | cons b x =>
      rw [List.map_cons, List.toFinset_cons, joins]
      split
      · rw [insert_eq_of_mem (by simp [*])]; omega
      · exact (card_insert_le _ _).trans (by omega)

/-- The entropy of the label counts is paid for by joins and unriffled cards. -/
lemma mass_entropy_le {M : ℕ} (x : List Label) (hx : x.length ≤ M) {A : Finset Label}
    (hA : ∀ l ∈ x, l ∈ A) :
    ∑ l ∈ A, negMulLog (x.count l) - negMulLog x.length ≤
      M * log 2 * joins x + log M * fresh x := by
  rcases Nat.eq_zero_or_pos x.length with h0 | h0
  · rw [List.length_eq_zero_iff] at h0
    simp [h0, joins, fresh]
  set K := (x.map coarse).toFinset
  set m : Option ℕ → ℕ := fun o => (x.map coarse).count o
  have m_none : m none = fresh x := by
    simp only [m, fresh, List.count, List.countP_map]
    exact List.countP_congr fun l _ => by cases l <;> simp [coarse]
  have m_some : ∀ t, m (some t) = x.count (.inr t) := fun t => by
    simp only [m, List.count, List.countP_map]
    exact List.countP_congr fun l _ => by cases l <;> simp [coarse]
  have total : ∑ o ∈ K, (m o : ℝ) = x.length := by
    have := List.sum_toFinset_count_eq_length (x.map coarse)
    rw [List.length_map] at this
    have : ∑ o ∈ K, m o = x.length := by convert this
    exact_mod_cast this
  have hs : (0 : ℝ) < x.length := by exact_mod_cast h0
  have k0 : 0 < #K := card_pos.mpr
    ⟨coarse x[0], List.mem_toFinset.mpr (List.mem_map_of_mem (List.getElem_mem h0))⟩
  have hk : (0 : ℝ) < #K := by exact_mod_cast k0
  -- the labels of riffled cards
  have riffled : ∑ l ∈ A, negMulLog (x.count l) ≤ ∑ o ∈ K, negMulLog (m o) +
      fresh x * log (fresh x) := by
    have left : ∑ l ∈ A, negMulLog (x.count l) ≤
        ∑ l ∈ x.toFinset.filter fun l => l.isRight, negMulLog (x.count l) := by
      rw [← sum_subset (s₁ := x.toFinset) (fun l hl => hA l (List.mem_toFinset.mp hl))
        fun l _ hl => by simp [List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hl)], sum_filter]
      refine sum_le_sum fun l _ => ?_
      split
      · rfl
      · rw [negMulLog]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (x.count l)) (log_natCast_nonneg (x.count l))]
    have right : ∑ l ∈ x.toFinset.filter (fun l => l.isRight), negMulLog (x.count l) =
        ∑ o ∈ K.erase none, negMulLog (m o) := by
      refine sum_nbij coarse ?_ ?_ ?_ ?_
      · intro l hl
        simp only [mem_filter, List.mem_toFinset] at hl
        rcases l with c | t
        · simp at hl
        · simp only [K, mem_erase, List.mem_toFinset, List.mem_map]
          exact ⟨by simp [coarse], _, hl.1, rfl⟩
      · rintro (a | a) ha (b | b) hb e <;> simp_all [coarse]
      · intro o ho
        simp only [K, coe_erase, Set.mem_sdiff, mem_coe, List.mem_toFinset, List.mem_map,
          Set.mem_singleton_iff] at ho
        obtain ⟨⟨l, hl, rfl⟩, hn⟩ := ho
        exact ⟨l, by cases l <;> simp_all [coarse], rfl⟩
      · rintro (c | t) hl
        · simp at hl
        · rw [coarse, Sum.elim_inr, m_some]
    refine left.trans (right.le.trans ?_)
    by_cases hn : none ∈ K
    · rw [← add_sum_erase _ _ hn, m_none, negMulLog]; linarith
    · rw [erase_eq_of_notMem hn]
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) (fresh x)) (log_natCast_nonneg (fresh x))
      linarith
  -- Gibbs' inequality against the uniform distribution on `K`
  have gibbs : ∑ o ∈ K, negMulLog (m o) + x.length * log x.length ≤ x.length * log #K := by
    have each : ∀ o ∈ K, negMulLog (m o) + m o * (log x.length - log #K) ≤
        x.length / #K - m o := by
      intro o ho
      have m0 : (0 : ℝ) < m o := by
        exact_mod_cast List.count_pos_iff.mpr (List.mem_toFinset.mp ho)
      have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (show (0 : ℝ) < x.length / (#K * m o) by positivity)) m0.le
      rw [log_div (by positivity) (by positivity), log_mul hk.ne' m0.ne'] at this
      have e : (m o : ℝ) * (x.length / (#K * m o) - 1) = x.length / #K - m o := by field_simp
      rw [e] at this
      simp only [negMulLog]; linarith
    have := sum_le_sum each
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, total, sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hk.ne'] at this
    linarith
  have joins_le : log #K ≤ joins x * log 2 := by
    rw [← log_pow]
    refine log_le_log hk ?_
    have h1 := card_coarse_le x
    have h2 := Nat.lt_two_pow_self (n := joins x)
    exact_mod_cast h1.trans h2
  have fresh_le : (fresh x : ℝ) * log (fresh x) ≤ log M * fresh x := by
    rcases Nat.eq_zero_or_pos (fresh x) with h | h
    · simp [h]
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (log_le_log (by exact_mod_cast h) ?_) (by positivity)
      exact_mod_cast List.countP_le_length.trans hx
  have l2 := log_pos (one_lt_two (α := ℝ))
  have : (x.length : ℝ) * log #K ≤ M * log 2 * joins x := by
    calc (x.length : ℝ) * log #K ≤ M * (joins x * log 2) :=
          mul_le_mul (by exact_mod_cast hx) joins_le (log_natCast_nonneg _) (by positivity)
      _ = _ := by ring
  rw [negMulLog]; linarith

end Shufflemath.HumanTime
