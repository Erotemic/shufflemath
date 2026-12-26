module

public import Shufflemath.HumanTime.AnySize

@[expose] public section

/-!
# The passes for a fixed threshold

`gaps_ge` loses `ε L² / 2` riffles of `L`, so it says nothing about large decks at a fixed `ε`.  Here the loss is `(3 / 2) ε L`
(`Script.Plays.gaps_ge_share`), so for every `ε < 2 / 3` a card needs a fixed share of `L` riffles.

Split the law of the final deck into the part below uniform, on which about one pair is together, and an excess of mass at
most `ε`.  Weigh a pair that is together after `k` passes by `2 ^ min k ν`.  The weights have an exponential moment (`Marked.coins`), so
the excess carries little more than its share `ε` of their mean `n - 1` (`share_le`).
-/

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {as : Script ι} {r r' : ι}

/-- The part of the law above uniform: a density `θ` of mass at most `ε`, and without it adjacent pairs are as rare as under uniform. -/
lemma Script.Plays.excess (h : as.Plays cap n r r') : ∃ θ : List ℕ → ℝ, (∀ l, 0 ≤ θ l ∧ θ l ≤ 1) ∧
    as.expect (fun S => θ (S r')) (newDeck n r) ≤ as.tv n r r' ∧ ∀ W : List ℕ → ℝ, (∀ l, 0 ≤ W l) →
      as.expect (fun S => (1 - θ (S r')) * W (S r')) (newDeck n r) ≤ (∑ σ : Equiv.Perm (Fin n), W (deck σ)) / n.factorial := by
  classical
  set P := fun σ : Equiv.Perm (Fin n) => as.prob r r' σ
  set u : ℝ := 1 / n.factorial with hu
  have u0 : 0 < u := by positivity
  have P0 : ∀ σ, 0 ≤ P σ := fun σ => by
    have := (isLaw h.legal).mono (fun _ => 0) (fun S => if S = onePile r' (deck σ) then (1 : ℝ) else 0) fun S _ => by
      split <;> norm_num
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · have := (isLaw h.legal).mul 0 fun _ => (1 : ℝ)
      simpa using this.symm
    · simp only [P, Script.prob, lawProb]; congr!
  let θ : List ℕ → ℝ := fun l => if x : ∃ σ : Equiv.Perm (Fin n), l = deck σ then 1 - min 1 (u / P x.choose) else 0
  have val : ∀ σ : Equiv.Perm (Fin n), θ (deck σ) = 1 - min 1 (u / P σ) := fun σ => by
    have x : ∃ τ : Equiv.Perm (Fin n), deck σ = deck τ := ⟨σ, rfl⟩
    simp only [θ, dite_eq_left x]
    rw [← deck_injective x.choose_spec]
  have low : ∀ σ, P σ * min 1 (u / P σ) ≤ u := fun σ => by
    rcases (P0 σ).eq_or_lt with z | z
    · rw [← z, zero_mul]; exact u0.le
    · calc _ ≤ P σ * (u / P σ) := mul_le_mul_of_nonneg_left (min_le_right _ _) z.le
        _ = u := mul_div_cancel₀ _ z.ne'
  refine ⟨θ, fun l => ?_, ?_, fun W W0 => ?_⟩
  · simp only [θ]
    split
    · have := min_le_left 1 (u / P (Exists.choose ‹_›))
      have : 0 ≤ min 1 (u / P (Exists.choose ‹_›)) := le_min zero_le_one (div_nonneg u0.le (P0 _))
      constructor <;> linarith
    · norm_num
  · rw [h.expect_eq_sum θ]
    have bal := h.sum_prob_sub
    have each : ∀ σ, P σ * θ (deck σ) ≤ (|P σ - u| + (P σ - u)) / 2 := fun σ => by
      rw [val]
      rcases le_total (P σ) u with le | le
      · rcases (P0 σ).eq_or_lt with z | z
        · rw [← z, zero_mul]; have := neg_abs_le (0 - u); linarith
        · rw [min_eq_left ((one_le_div z).mpr le), sub_self, mul_zero]; have := neg_abs_le (P σ - u); linarith
      · have z := u0.trans_le le
        rw [min_eq_right ((div_le_one z).mpr le), abs_of_nonneg (sub_nonneg.mpr le), mul_sub, mul_div_cancel₀ _ z.ne']; linarith
    refine (sum_le_sum fun σ _ => each σ).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, bal, add_zero]; rfl
  · rw [h.expect_eq_sum fun l => (1 - θ l) * W l, sum_div]
    refine sum_le_sum fun σ _ => ?_
    rw [val, sub_sub_cancel, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (low σ) (W0 _)).trans (le_of_eq (by rw [hu]; ring))

/-- `2 ^ (min k ν - ν)`: what a pair weighs that is together after `k` passes. -/
noncomputable def capped (ν : ℕ) (o : Option ℕ) : ℝ := hope ν o - 1

/-- An event of mass `ε` holds little more than its share of the weights. -/
lemma share_le (h : as.Plays cap n r r') {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} {G C : ℕ}
    (hJ : Marked n J (as.view (newView n r)) G C)
    (e : ∀ f : (ι → List ℕ) → ℝ, J (fun p => f p.1) = as.expect f (newDeck n r)) {θ : List ℕ → ℝ} (h0 : ∀ l, 0 ≤ θ l ∧ θ l ≤ 1)
    {ε : ℝ} (hθ : as.expect (fun S => θ (S r')) (newDeck n r) ≤ ε) (ν : ℕ) :
    J (fun p => θ (p.1 r') * ∑ g ∈ range (n - 1), capped ν (p.2 r' g)) ≤ 3 / 2 * (ε * (n - 1 : ℕ) / 2 ^ ν + 1) := by
  have t0 := Real.log_pos one_lt_two
  set t := Real.log 2
  have t1 : 1 ≤ 3 / 2 * t := by have := Real.log_two_gt_d9; simp only [t]; linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (n - 1 : ℕ) / 2 ^ ν := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have ε0 : 0 ≤ ε := by
    refine le_trans ?_ hθ
    rw [← e]
    have z := hJ.mean.mul 0 fun _ => 1
    simp only [zero_mul] at z
    rw [← z]; exact hJ.mean.mono _ _ fun p _ => (h0 _).1
  have w0 : ∀ o, 0 ≤ capped ν o := fun o => sub_nonneg.mpr (one_le_hope ν o)
  have w1 : ∀ o, capped ν o ≤ 1 := fun o => by
    cases o with
    | none => simp [capped, hope]
    | some k => simp only [capped, hope, add_sub_cancel_left]; exact pow_le_one₀ (by norm_num) (by norm_num)
  -- `2 ^ w ≤ 1 + w`
  have chord : ∀ o, Real.exp (t * capped ν o) ≤ hope ν o := fun o => by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ t) (sub_nonneg.mpr (w1 o)) (w0 o) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [show Real.exp t = 2 from Real.exp_log two_pos] at this
    rw [mul_comm]
    refine this.trans (le_of_eq ?_)
    simp only [capped]; ring
  have point : ∀ p : (ι → List ℕ) × Marks ι, θ (p.1 r') * ∑ g ∈ range (n - 1), capped ν (p.2 r' g) ≤
      x / t * θ (p.1 r') + Real.exp (-x) / t * prodGaps (hope ν) (as.view (newView n r)) p.2 := by
    intro p
    set Z := ∑ g ∈ range (n - 1), capped ν (p.2 r' g)
    have hP : Real.exp (t * Z) ≤ prodGaps (hope ν) (as.view (newView n r)) p.2 := by
      rw [prodGaps, prod_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length, mul_sum, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun g _ => chord _
    have th := h0 (p.1 r')
    have key : θ (p.1 r') * (t * Z - x) ≤ Real.exp (t * Z - x) := by
      rcases le_total 0 (t * Z - x) with s | s
      · refine (mul_le_of_le_one_left s th.2).trans ?_
        linarith [Real.add_one_le_exp (t * Z - x)]
      · exact (mul_nonpos_of_nonneg_of_nonpos th.1 s).trans (Real.exp_pos _).le
    rw [sub_eq_neg_add, Real.exp_add] at key
    have := key.trans (mul_le_mul_of_nonneg_left hP (Real.exp_pos (-x)).le)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ t0]
    linarith
  refine (hJ.mean.mono _ _ fun p _ => point p).trans ?_
  rw [hJ.mean.add, hJ.mean.mul, hJ.mean.mul, e fun S => θ (S r')]
  have moment : Real.exp (-x) * J (fun p => prodGaps (hope ν) (as.view (newView n r)) p.2) ≤ 1 := by
    have a : ((1 : ℝ) + (1 / 2) ^ ν) ^ (n - 1) ≤ Real.exp x := by
      refine (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ ν)] :
        (1 : ℝ) + (1 / 2) ^ ν ≤ Real.exp ((1 / 2) ^ ν)) _).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul, hx, one_div, inv_pow, div_eq_mul_inv]
    calc _ ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_left ((hJ.coins ν).trans a) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc _ ≤ (x * ε + 1) / t := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hθ x0) moment) t0.le
    _ ≤ 3 / 2 * (x * ε + 1) := by
        rw [div_le_iff₀ t0]
        nlinarith [mul_le_mul_of_nonneg_left t1 (by positivity : 0 ≤ x * ε + 1)]
    _ = _ := by rw [hx]; ring

/-- **The count of gaps, for any scale `μ`**: the loss grows with `ε μ`, not with its square. -/
theorem Script.Plays.gaps_ge_scale (h : as.Plays cap n r r') (hn : 0 < n) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (μ : ℕ) :
    (μ : ℝ) * (n - 1 : ℕ) ≤ 2 * 2 ^ μ + 3 / 2 * (ε * μ * (n - 1 : ℕ)) +
      as.total Action.gapCount (newView n r) + μ * as.total Action.cutCount (newView n r) := by
  classical
  rcases μ.eq_zero_or_pos with rfl | μ0
  · simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, add_zero]; positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr μ0
  obtain ⟨J, hJ, e⟩ := exists_marks h.legal
  obtain ⟨θ, h0, hθ, rest⟩ := h.excess
  -- where to cap the weights
  have ex : ∃ ν, 2 ^ m ≤ (m + 1) * 2 ^ ν := ⟨m, Nat.le_mul_of_pos_left _ (Nat.succ_pos m)⟩
  obtain ⟨ν, cover, few⟩ : ∃ ν, 2 ^ m ≤ (m + 1) * 2 ^ ν ∧ (m + 1) * 2 ^ ν ≤ 2 ^ (m + 1) := by
    refine ⟨Nat.find ex, Nat.find_spec ex, ?_⟩
    rcases hk : Nat.find ex with _ | k
    · have := Nat.lt_two_pow_self (n := m + 1); omega
    · have := Nat.find_min ex (m := k) (by omega)
      have a : (m + 1) * 2 ^ (k + 1) = 2 * ((m + 1) * 2 ^ k) := by ring
      rw [a, pow_succ]; omega
  have cover : (2 : ℝ) ^ m ≤ (m + 1) * 2 ^ ν := by exact_mod_cast cover
  have few : ((m : ℝ) + 1) * 2 ^ ν ≤ 2 ^ (m + 1) := by exact_mod_cast few
  have flat : ∀ k : ℕ, (2 : ℝ) ^ k * ((m + 1 : ℕ) - k) ≤ 2 ^ m := fun k => by
    rcases Nat.lt_or_ge m k with c | c
    · have : ((m + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast c
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
      have : ((d + 1 : ℕ) : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self (n := d)
      rw [pow_add]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) this) (by positivity)
      push_cast; ring
  let W : List ℕ → ℝ := fun l => #{g ∈ range (n - 1) | Adj l g}
  have W0 : ∀ l, 0 ≤ W l := fun _ => Nat.cast_nonneg _
  have point : ∀ p, Truthful n (as.view (newView n r)) p → sumGaps (massOf (m + 1 : ℕ)) (as.view (newView n r)) p.2 ≤
      2 ^ m * ((1 - θ (p.1 r')) * W (p.1 r')) +
        (m + 1) * 2 ^ ν * (θ (p.1 r') * ∑ g ∈ range (n - 1), capped ν (p.2 r' g)) := by
    intro p hp
    have th := h0 (p.1 r')
    rw [sumGaps, sum_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length]
    have a : ∑ g ∈ range (n - 1), massOf (m + 1 : ℕ) (p.2 r' g) ≤ 2 ^ m * W (p.1 r') := by
      simp only [W, card_filter, Nat.cast_sum, mul_sum]
      refine sum_le_sum fun g _ => ?_
      cases hg : p.2 r' g with
      | none => simp only [massOf]; positivity
      | some k => rw [ite_eq_left (hp.2 r' g (by simp [hg])), Nat.cast_one, mul_one]; exact flat k
    have b : ∑ g ∈ range (n - 1), massOf (m + 1 : ℕ) (p.2 r' g) ≤
        (m + 1) * 2 ^ ν * ∑ g ∈ range (n - 1), capped ν (p.2 r' g) := by
      rw [mul_sum]
      refine sum_le_sum fun g _ => ?_
      cases p.2 r' g with
      | none => simp [massOf, capped, hope]
      | some k =>
        simp only [massOf, capped, hope, add_sub_cancel_left]
        rcases le_total ν k with c | c
        · rw [Nat.sub_eq_zero_of_le c, pow_zero, mul_one]; exact (flat k).trans cover
        · have : (2 : ℝ) ^ ν * (1 / 2) ^ (ν - k) = 2 ^ k := by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c
            rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← mul_pow]; norm_num
          rw [mul_assoc, this, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have := mul_le_mul_of_nonneg_left a (sub_nonneg.mpr th.2)
    have := mul_le_mul_of_nonneg_left b th.1
    linarith
  have mass := (hJ.mass (m + 1 : ℕ) (by positivity)).trans (add_le_add_left (add_le_add_left (hJ.mean.mono _ _ point) _) _)
  rw [hJ.mean.add, hJ.mean.mul, hJ.mean.mul, e fun S => (1 - θ (S r')) * W (S r')] at mass
  have one : as.expect (fun S => (1 - θ (S r')) * W (S r')) (newDeck n r) ≤ 1 := by
    refine (rest W W0).trans ((avg_adj hn).trans_le ?_)
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  have two := share_le h hJ e h0 (hθ.trans hε) ν
  have one := mul_le_mul_of_nonneg_left one (by positivity : (0 : ℝ) ≤ 2 ^ m)
  have two := mul_le_mul_of_nonneg_left two (by positivity : (0 : ℝ) ≤ (m + 1) * 2 ^ ν)
  have e2 : ((m : ℝ) + 1) * 2 ^ ν * (3 / 2 * (ε * (n - 1 : ℕ) / 2 ^ ν + 1)) =
      3 / 2 * (ε * (m + 1) * (n - 1 : ℕ)) + 3 / 2 * ((m + 1) * 2 ^ ν) := by field_simp
  rw [e2] at two
  have e3 : (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [e3] at few ⊢
  push_cast at mass ⊢
  linarith

/-- **Every deck, every hand, a fixed threshold.**  With `L = ⌊log₂ (n - 1)⌋`, a card needs about `(1 - 3 ε / 2) L` riffles, and a cut
stands for at most `L` gaps. -/
theorem Script.Plays.gaps_ge_share (h : as.Plays cap n r r') (hn : 3 ≤ n) {ε : ℝ} (hε : as.tv n r r' ≤ ε) {L : ℕ}
    (hL : L = Nat.log 2 (n - 1)) : ((n : ℝ) - 1) * (L - 2 - 3 / 2 * ε * L) ≤
      as.total Action.gapCount (newView n r) + L * as.total Action.cutCount (newView n r) := by
  have pw : (2 : ℝ) ^ L ≤ (n - 1 : ℕ) := by exact_mod_cast hL ▸ Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0)
  have key := h.gaps_ge_scale (by omega) hε L
  rw [Nat.cast_sub (by omega), Nat.cast_one] at pw key
  linarith

end Shufflemath.HumanTime
