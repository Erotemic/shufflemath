module

public import Shufflemath.HumanTime.OneHand

@[expose] public section

/-!
# Riffles that sometimes fail

Each riffle does nothing with probability `δ`, independently, but takes its time all the same.
`Script.thin δ as F` averages `F` over the scripts that are left when each riffle of `as` is dropped with probability `δ`,
so `thin 0 as F = F as` (`thin_zero`), and `faultyTV` is the distance from uniform of the averaged law.

One pass keeps two neighbours together with probability `ρ = (1 + δ) / 2` instead of `1 / 2`, and that is all
that changes:

* `faulty_riffles_tv`: `m` riffles of one pile come within `n (n - 1) / 2 · ρ ^ m` of uniform;
* `Script.Plays.faulty_gaps_ge`: with `ρ ^ -L ≤ n - 1`, every legal script has
  `(cap - 1) passes + L cuts ≥ (n - 1) (L - (1 + δ) / (1 - δ) · (1 + (n - 1) ε))`;
* `faulty_hand`: both, priced, for a deck that fits in one hand.  A failure rate `δ` stretches the
  leading term of either bound by the factor `1 / (1 - log₂ (1 + δ))`;
* `Script.Plays.faulty_three_cuts`, `Script.Plays.faulty_four_cuts`, `Script.Plays.faulty_mixing`: as many cuts as with perfect riffles.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {δ : ℝ}

/-! ### Dropping riffles -/

/-- Mean of `F` over the scripts left when each riffle is dropped with probability `δ`. -/
noncomputable def Script.thin (δ : ℝ) : Script ι → (Script ι → ℝ) → ℝ
  | [], F => F []
  | .riffle i :: as, F => δ * thin δ as F + (1 - δ) * thin δ as fun bs => F (.riffle i :: bs)
  | .cut i j k :: as, F => thin δ as fun bs => F (.cut i j k :: bs)
  | .stack i j :: as, F => thin δ as fun bs => F (.stack i j :: bs)

/-- Distance from uniform when each riffle fails with probability `δ`. -/
noncomputable def Script.faultyTV (δ : ℝ) (n : ℕ) (as : Script ι) (r r' : ι) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), |as.thin δ (fun bs => bs.prob r r' σ) - 1 / n.factorial|) / 2

omit [DecidableEq ι] [Fintype ι] in
theorem Script.thin_zero (as : Script ι) (F : Script ι → ℝ) : as.thin 0 F = F as := by
  induction as generalizing F with
  | nil => rfl
  | cons a as ih => cases a <;> simp [thin, ih]

omit [Fintype ι] in
/-- Without failures nothing changes. -/
theorem Script.faultyTV_zero (as : Script ι) (r r' : ι) : as.faultyTV 0 n r r' = as.tv n r r' := by
  simp only [faultyTV, thin_zero, tv]

omit [DecidableEq ι] [Fintype ι] in
lemma Script.thin_mean (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (as : Script ι) : Mean (fun _ => True) (as.thin δ) := by
  induction as with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h => h _ trivial⟩
  | cons a as ih =>
    cases a with
    | riffle i =>
      refine ⟨fun f g => ?_, fun c f => ?_, ?_, fun f g h => ?_⟩
      · simp only [thin, ih.add]; ring
      · simp only [thin, ih.mul]; ring
      · simp only [thin, ih.one]; ring
      · exact add_le_add (mul_le_mul_of_nonneg_left (ih.mono _ _ h) h0)
          (mul_le_mul_of_nonneg_left (ih.mono _ _ fun _ _ => h _ trivial) (by linarith))
    | cut i j k => exact ⟨fun _ _ => ih.add _ _, fun _ _ => ih.mul _ _, ih.one, fun _ _ h =>
        ih.mono _ _ fun _ _ => h _ trivial⟩
    | stack i j => exact ⟨fun _ _ => ih.add _ _, fun _ _ => ih.mul _ _, ih.one, fun _ _ h =>
        ih.mono _ _ fun _ _ => h _ trivial⟩

lemma Mean.abs_le {α : Type*} {P : α → Prop} {T : (α → ℝ) → ℝ} (h : Mean P T) (f : α → ℝ) :
    |T f| ≤ T fun x => |f x| := by
  refine _root_.abs_le.mpr ⟨?_, h.mono _ _ fun x _ => le_abs_self _⟩
  have := h.mono (fun x => -1 * |f x|) f fun x _ => by linarith [neg_abs_le (f x)]
  rw [h.mul] at this; linarith

/-- The faulty script is no further from uniform than the scripts it stands for are on average. -/
theorem Script.faultyTV_le (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (as : Script ι) (r r' : ι) :
    as.faultyTV δ n r r' ≤ as.thin δ fun bs => bs.tv n r r' := by
  have M := as.thin_mean h0 h1
  have e : (as.thin δ fun bs => bs.tv n r r') =
      (∑ σ : Equiv.Perm (Fin n), as.thin δ fun bs => |bs.prob r r' σ - 1 / n.factorial|) / 2 := by
    rw [← M.sum, div_eq_inv_mul, ← M.mul]
    simp only [tv, div_eq_inv_mul]
  rw [e, faultyTV]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by norm_num)
  refine Eq.trans_le ?_ (M.abs_le _)
  have := M.add (fun bs => bs.prob r r' σ) fun _ => -(1 / n.factorial : ℝ)
  rw [M.const] at this
  simp only [sub_eq_add_neg, this]

/-! ### One pile, from above -/

omit [DecidableEq ι] [Fintype ι] in
/-- What halves with every riffle shrinks by `(1 + δ) / 2` with a faulty one. -/
lemma thin_riffles (r : ι) (F : Script ι → ℝ) {A : ℝ} (m : ℕ)
    (h : ∀ k, F (List.replicate k (.riffle r)) ≤ A * (1 / 2) ^ k) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Script.thin δ (List.replicate m (.riffle r)) F ≤ A * ((1 + δ) / 2) ^ m := by
  induction m generalizing F A with
  | zero => simpa [Script.thin] using h 0
  | succ m ih =>
    have a := ih F h
    have b := ih (fun bs => F (.riffle r :: bs)) (A := A / 2) fun k =>
      (h (k + 1)).trans_eq (by rw [pow_succ]; ring)
    rw [List.replicate_succ, Script.thin, pow_succ]
    have := mul_le_mul_of_nonneg_left a h0
    have := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)
    linarith

/-- **Riffling one pile with failures.** -/
theorem faulty_riffles_tv (r : ι) (h2 : 2 ≤ n) (m : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    Script.faultyTV δ n (List.replicate m (.riffle r)) r r ≤ n * (n - 1) / 2 * ((1 + δ) / 2) ^ m :=
  (Script.faultyTV_le h0 h1 _ r r).trans <| thin_riffles r _ m (fun k => (riffles_tv r h2 k).trans_eq (by
    rw [pow_succ, div_pow, one_pow]; field_simp)) h0 h1

/-! ### The law of a faulty script, with marks -/

lemma Mean.mix {α : Type*} {P : α → Prop} {T U : (α → ℝ) → ℝ} (hT : Mean P T) (hU : Mean P U) (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) : Mean P fun f => δ * T f + (1 - δ) * U f where
  add f g := by rw [hT.add, hU.add]; ring
  mul c f := by rw [hT.mul, hU.mul]; ring
  one := by rw [hT.one, hU.one]; ring
  mono f g h := add_le_add (mul_le_mul_of_nonneg_left (hT.mono _ _ h) h0)
    (mul_le_mul_of_nonneg_left (hU.mono _ _ h) (by linarith))

lemma riffle_still {α : Type*} (l : List α) : riffle (List.replicate l.length false) l = l := by
  have : ∀ l : List α, merge (List.replicate l.length false) l [] = l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.replicate_succ, merge, ih]
  simp [riffle, this]

/-- A failed riffle: the cards stay, and every pair has sat through one more pass. -/
def fail (i : ι) (p : (ι → List ℕ) × Marks ι) : (ι → List ℕ) × Marks ι :=
  (p.1, update p.2 i fun g => (p.2 i g).map (· + 1))

variable {D : ι → List (Option ℕ)}

lemma Truthful.fail {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) (i : ι) :
    Truthful n ((Action.riffle i).view D) (fail i p) := by
  refine ⟨?_, fun x g hg => ?_⟩
  · have := h.1.riffle (i := i) (w := List.replicate (p.1 i).length false) (by simp)
    rwa [riffle_still, update_eq_self] at this
  · by_cases hx : x = i
    · subst hx; exact h.2 x g (by simpa [HumanTime.fail] using hg)
    · exact h.2 x g (by simpa [HumanTime.fail, hx] using hg)

/-- `x ^ k` for a living pair that has sat through `k` passes. -/
def wear (x : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => x ^ k

def wearLoad (x μ : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => x ^ k * (μ - k)

lemma wearLoad_le {x : ℝ} (hx : 0 ≤ x) (μ : ℝ) (o : Option ℕ) : wearLoad x μ o ≤ μ * wear x o := by
  cases o with
  | none => simp [wearLoad, wear]
  | some k =>
    simp only [wearLoad, wear]
    have : (0 : ℝ) ≤ x ^ k * k := by positivity
    linarith

lemma wear_map (x : ℝ) (o : Option ℕ) : wear x (o.map (· + 1)) = x * wear x o := by
  cases o <;> simp [wear, pow_succ, mul_comm]

lemma wearLoad_map {x ρ : ℝ} (e : ρ * x = 1) (μ : ℝ) (o : Option ℕ) :
    ρ * wearLoad x μ (o.map (· + 1)) = wearLoad x μ o - wear x o := by
  cases o with
  | none => simp [wearLoad, wear]
  | some k =>
    simp only [wearLoad, wear, Option.map_some, pow_succ]; push_cast
    linear_combination x ^ k * (μ - (k + 1)) * e

/-- As `Marked`, for pairs that survive a pass with probability `1 / x`. -/
structure Worn (n : ℕ) (x : ℝ) (J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ) (D : ι → List (Option ℕ))
    (G C : ℕ) : Prop where
  mean : Mean (Truthful n D) J
  place : ∀ i g, J (fun p => wear x (p.2 i g)) ≤ 1
  mass : ∀ μ : ℝ, 0 ≤ μ →
    μ * (n - 1 : ℕ) ≤ J (fun p => sumGaps (wearLoad x μ) D p.2) + G + μ * C

variable {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} {G C : ℕ} {x : ℝ}

lemma Worn.stack (h : Worn n x J D G C) {i j : ι} (ha : (Action.stack i j).Legal cap D) :
    Worn n x (fun f => J (act D (.stack i j) f)) (doStack i j D) G C := by
  have last : ∀ p, Truthful n D p → p.2 i ((D i).length - 1) = none := fun p hp => by
    by_contra e
    have := hp.lt e
    have := List.length_pos_of_ne_nil ha.2.1
    omega
  refine ⟨h.mean.act ha, fun y g => ?_, fun μ hμ => ?_⟩
  · simp only [act, markStack]
    by_cases hy : y = j
    · subst hy; simp [wear, h.mean.const]
    by_cases hx : y = i
    · subst hx
      simp only [update_of_ne hy, update_self]
      split <;> exact h.place _ _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place y g
  · refine (h.mass μ hμ).trans_eq ?_
    congr 2
    exact h.mean.congr fun p hp => (sumGaps_stack _ _ ha.1 ha.2.1 ha.2.2 (by rw [last p hp]; rfl)).symm

lemma Worn.cut (h : Worn n x J D G C) (hx0 : 0 ≤ x) {i j : ι} {k : ℕ} (ha : (Action.cut i j k).Legal cap D) :
    Worn n x (fun f => J (act D (.cut i j k) f)) (doCut i j k D) G (C + 1) := by
  obtain ⟨hij, hj, hk, hk'⟩ := ha
  refine ⟨h.mean.act (cap := cap) (a := .cut i j k) ⟨hij, hj, hk, hk'⟩, fun y g => ?_, fun μ hμ => ?_⟩
  · simp only [act, markCut]
    by_cases hx : y = i
    · subst hx
      simp only [update_self]
      split
      · exact h.place _ _
      · simp [wear, h.mean.const]
    by_cases hy : y = j
    · subst hy; simp only [update_of_ne hx, update_self]; exact h.place i _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place y g
  · have e := h.mean.congr fun p _ => sumGaps_cut (wearLoad x μ) p.2 hij hj hk hk'
    rw [h.mean.add] at e
    have lost : J (fun p => wearLoad x μ (p.2 i (k - 1))) ≤ μ := by
      refine (h.mean.mono _ _ fun p _ => wearLoad_le hx0 μ _).trans ?_
      rw [h.mean.mul]
      exact mul_le_of_le_one_right hμ (h.place _ _)
    have := h.mass μ hμ
    simp only [act]
    push_cast
    linarith

lemma Worn.riffle (h : Worn n x J D G C) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hx : (1 + δ) / 2 * x = 1) {i : ι}
    (ha : (Action.riffle i).Legal cap D) :
    Worn n x (fun f => δ * J (fun p => f (fail i p)) + (1 - δ) * J (act D (.riffle i) f))
      ((Action.riffle i).view D) (G + ((D i).length - 1)) C := by
  obtain ⟨m, hm⟩ : ∃ m, (D i).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by have := ha.1; omega)).symm⟩
  have len : ∀ y, ((Action.riffle i).view D y).length = (D y).length := by
    intro y; by_cases hy : y = i <;> simp [Action.view, hy]
  have hx0 : 0 ≤ x := by nlinarith
  have failed : Mean (Truthful n ((Action.riffle i).view D)) fun f => J (fun p => f (fail i p)) :=
    ⟨fun _ _ => h.mean.add _ _, fun _ _ => h.mean.mul _ _, h.mean.one, fun _ _ hfg =>
      h.mean.mono _ _ fun p hp => hfg _ (hp.fail i)⟩
  refine ⟨failed.mix (h.mean.act ha) h0 h1, fun y g => ?_, fun μ hμ => ?_⟩
  · by_cases hy : y = i
    · subst hy
      have a : J (fun p => wear x ((fail y p).2 y g)) ≤ x := by
        simp only [fail, update_self, wear_map, h.mean.mul]
        exact mul_le_of_le_one_right hx0 (h.place y g)
      have b : J (act D (.riffle y) fun p => wear x (p.2 y g)) ≤ x / 2 := by
        simp only [act, update_self, hm]
        by_cases hg : g < m
        · have each : ∀ M : ℕ → Option ℕ, coin (m + 1) (fun w => wear x (markRiffle (m + 1) w M g)) =
              x / 2 * coin m fun w => wear x (M (src w g)) := by
            intro M
            rw [coin_mark hg _ rfl, div_eq_inv_mul, ← coin_mul, ← coin_mul]
            exact coin_congr fun w _ => by rw [wear_map]; ring
          simp only [each, h.mean.mul]
          rw [h.mean.coin]
          exact mul_le_of_le_one_right (by positivity)
            ((coin_mono fun w _ => h.place y _).trans_eq (coin_const m 1))
        · simp only [markRiffle, Nat.add_lt_add_iff_right, hg, false_and, ite_false, wear, coin_const, h.mean.const]
          positivity
      have := mul_le_mul_of_nonneg_left a h0
      have := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)
      linarith
    · simp only [fail, act, update_of_ne hy, coin_const]
      linarith [h.place y g]
  · set R : (ι → List ℕ) × Marks ι → ℝ := fun p =>
      ∑ y ∈ univ.erase i, ∑ g ∈ range ((D y).length - 1), wearLoad x μ (p.2 y g)
    set A : (ι → List ℕ) × Marks ι → ℝ := fun p => ∑ g ∈ range m, wearLoad x μ ((p.2 i g).map (· + 1))
    have here : ∀ p, sumGaps (wearLoad x μ) D p.2 =
        R p + ((1 + δ) / 2 * A p + ∑ g ∈ range m, wear x (p.2 i g)) := fun p => by
      have e : ∀ o, wearLoad x μ o = (1 + δ) / 2 * wearLoad x μ (o.map (· + 1)) + wear x o := fun o => by
        rw [wearLoad_map hx, sub_add_cancel]
      rw [sumGaps, ← add_sum_erase _ _ (mem_univ i), hm, mul_sum, ← sum_add_distrib, add_comm]
      exact congrArg _ (sum_congr rfl fun g _ => e _)
    have bad : ∀ p, sumGaps (wearLoad x μ) ((Action.riffle i).view D) (fail i p).2 = R p + A p := fun p => by
      simp only [sumGaps, len]
      rw [← add_sum_erase _ _ (mem_univ i), hm, add_comm]
      refine congrArg₂ _ (sum_congr rfl fun y hy => ?_) ?_
      · simp only [fail, update_of_ne (ne_of_mem_erase hy)]
      · simp only [fail, update_self, Nat.add_sub_cancel, A]
    have good : act D (.riffle i) (fun p => sumGaps (wearLoad x μ) ((Action.riffle i).view D) p.2) =
        fun p => R p + 1 / 2 * A p := funext fun p => by
      have each : ∀ w, sumGaps (wearLoad x μ) ((Action.riffle i).view D)
          (update p.2 i (markRiffle (m + 1) w (p.2 i))) =
            R p + ∑ g ∈ range m, wearLoad x μ (markRiffle (m + 1) w (p.2 i) g) := fun w => by
        simp only [sumGaps, len]
        rw [← add_sum_erase _ _ (mem_univ i), hm, add_comm]
        refine congrArg₂ _ (sum_congr rfl fun y hy => ?_) ?_
        · simp only [update_of_ne (ne_of_mem_erase hy)]
        · simp only [update_self, Nat.add_sub_cancel]
      simp only [act, hm, each]
      rw [coin_add, coin_const, coin_mark_sum m _ rfl]
      ring
    have used : J (fun p => ∑ g ∈ range m, wear x (p.2 i g)) ≤ m := by
      rw [h.mean.sum]
      exact (sum_le_sum fun g _ => h.place i g).trans_eq (by simp)
    have := h.mass μ hμ
    simp only [here, h.mean.add, h.mean.mul] at this
    simp only [bad, good, h.mean.add, h.mean.mul, hm]
    push_cast [Nat.add_sub_cancel]
    linarith

omit [DecidableEq ι] [Fintype ι] in
lemma Script.thin_snoc (as : Script ι) (a : Action ι) (F : Script ι → ℝ) : (as ++ [a]).thin δ F =
    match a with
    | .riffle _ => δ * as.thin δ F + (1 - δ) * as.thin δ fun bs => F (bs ++ [a])
    | _ => as.thin δ fun bs => F (bs ++ [a]) := by
  induction as generalizing F with
  | nil => cases a <;> rfl
  | cons b as ih => cases a <;> cases b <;> simp only [List.cons_append, thin, ih] <;> ring

/-- Every faulty script has marks, and they do not disturb the cards. -/
theorem exists_worn (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hx : (1 + δ) / 2 * x = 1) {as : Script ι} {r : ι}
    (h : as.Legal cap (newView n r)) : ∃ J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ,
      Worn n x J (as.view (newView n r)) (as.total Action.gapCount (newView n r))
        (as.total Action.cutCount (newView n r)) ∧
      ∀ f : (ι → List ℕ) → ℝ, J (fun p => f p.1) = as.thin δ fun bs => bs.expect f (newDeck n r) := by
  have hx0 : 0 ≤ x := by nlinarith
  induction as using List.reverseRecOn with
  | nil =>
    set M : Marks ι := fun i g => if i = r ∧ g + 1 < n then some 0 else none
    have only : ∀ i ≠ r, ((newView n r i).length - 1) = 0 := fun i hi => by simp [onePile_other hi]
    have size : (newView n r r).length = n := by simp [onePile_same]
    have here : ∀ g ∈ range (n - 1), M r g = some 0 := fun g hg => by
      have := mem_range.mp hg
      simp [M, show g + 1 < n by omega]
    refine ⟨fun f => f (newDeck n r, M), ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h =>
      h _ ⟨fits_start n r, fun i g hg => ?_⟩⟩, fun i g => ?_, fun μ _ => ?_⟩, fun f => rfl⟩
    · simp only [M] at hg
      split at hg
      · rename_i c
        rw [c.1]
        change Adj (onePile r (List.range n) r) g
        rw [onePile_same]
        exact ⟨g, List.getElem?_range (by omega), List.getElem?_range (by omega)⟩
      · exact absurd rfl hg
    · simp only [M]; split <;> simp [wear]
    · simp only [Script.view, sumGaps, Script.total]
      rw [sum_eq_single r (fun i _ hi => by rw [only i hi]; simp) (by simp), size,
        sum_congr rfl fun g hg => by rw [here g hg]]
      simp [wearLoad, mul_comm]
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    obtain ⟨J, hJ, e⟩ := ih h.1
    have run : ∀ f, J (act (Script.view as (newView n r)) a fun p => f p.1) =
        Script.thin δ as fun bs => Script.expect (bs ++ [a]) f (newDeck n r) := fun f => by
      simp only [Script.expect_snoc]
      rw [← e]
      refine hJ.mean.congr fun p hp => ?_
      cases a with
      | riffle i => simp only [act, Action.expect, hp.1.length i]
      | cut i j k => rfl
      | stack i j => rfl
    rw [Script.view_snoc, Script.total_snoc, Script.total_snoc]
    cases a with
    | riffle i => exact ⟨_, hJ.riffle h0 h1 hx h.2, fun f => by
        rw [Script.thin_snoc, ← run f, ← e f]; rfl⟩
    | cut i j k => exact ⟨_, hJ.cut hx0 h.2, fun f => by rw [Script.thin_snoc, ← run f]⟩
    | stack i j => exact ⟨_, hJ.stack h.2, fun f => by rw [Script.thin_snoc, ← run f]⟩

/-! ### Every faulty script, from below -/

/-- A riffle that does nothing with probability `δ`. -/
noncomputable def Mixer.faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : Mixer where
  mean l f := δ * f l + (1 - δ) * Mixer.riffle.mean l f
  perm l := Mean.mix ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ h => h _ (.refl l)⟩ (Mixer.riffle.perm l) h0 h1

/-- The law of a faulty script, on states. -/
noncomputable abbrev faultyLaw (δ : ℝ) (n : ℕ) (as : Script ι) (r : ι) : ((ι → List ℕ) → ℝ) → ℝ :=
  fun f => as.thin δ fun bs => bs.expect f (newDeck n r)

/-- Faulty riffles are one way of mixing piles, so what holds for every way holds for them. -/
lemma handled_faulty (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (r : ι) (as : Script ι) : Handled n r as (faultyLaw δ n as r) := by
  induction as using List.reverseRecOn with
  | nil => exact .new
  | append_singleton as a ih =>
    have M := Script.thin_mean h0 h1 as
    convert ih.step a (Mixer.faulty h0 h1) using 2 with f
    rw [faultyLaw, Script.thin_snoc]
    simp only [Script.expect_snoc]
    cases a with
    | riffle i =>
      have e : (Action.riffle i).by (Mixer.faulty h0 h1) f =
          fun S => δ * f S + (1 - δ) * (Action.riffle i).expect f S := funext fun S => by
        simp only [Action.by, Mixer.faulty, update_eq_self]; rfl
      have lin : ∀ (bs : Script ι) (g : (ι → List ℕ) → ℝ) S, bs.expect (fun S => δ * f S + (1 - δ) * g S) S =
          δ * bs.expect f S + (1 - δ) * bs.expect g S := fun bs g => by
        induction bs with
        | nil => exact fun _ => rfl
        | cons b bs ih =>
          intro S
          cases b with
          | riffle j => simp only [Script.expect, Action.expect, ih, coin_add, coin_mul]
          | cut => exact ih _
          | stack => exact ih _
      simp only [e, faultyLaw, lin, M.add, M.mul]
    | cut i j k => rfl
    | stack i j => rfl

/-- **Three cuts**, with failures. -/
theorem Script.Plays.faulty_three_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hcap : cap < n) (hn : 2 ≤ n) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (small : ε < 1 / n) :
    3 ≤ as.total Action.cutCount (newView n r) :=
  h.three_cuts_by (handled_faulty h0 h1 r as) hcap hn hε small

/-- **Four cuts** for two full hands, with failures. -/
theorem Script.Plays.faulty_four_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (c4 : 4 ≤ cap) (big : 2 * cap ≤ n + 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (small : ε < 1 / n) :
    4 ≤ as.total Action.cutCount (newView n r) :=
  h.four_cuts_by (handled_faulty h0 h1 r as) c4 big hε small

/-- **Mixing**, with failures: they do not lower the number of stacks. -/
theorem Script.Plays.faulty_mixing {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (h0 : 0 ≤ δ)
    (h1 : δ ≤ 1) (hn : 0 < n) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) (e0 : 0 < ε) (hu : 1 / n + ε < 1) :
    n * Real.log n + (n - cap) * Real.log 2 ≤ n * Real.log cap +
      cap * Real.log 2 * (as.total Action.stackCount (newView n r) : ℕ) + (1 + n * ε) * Real.log (1 + n * ε) :=
  h.mixing_by (handled_faulty h0 h1 r as) hn hε e0 hu

/-- The heaviest that a pair can be. -/
lemma wearLoad_top (hx : 1 < x) (L k : ℕ) : x ^ k * (L - k) ≤ x ^ L / (x - 1) := by
  have h : 0 < x - 1 := by linarith
  rcases Nat.lt_or_ge L k with c | c
  · have : (L : ℝ) ≤ k := by exact_mod_cast c.le
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans (by positivity)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le c
    have b := one_add_mul_le_pow (a := x - 1) (by linarith) t
    rw [le_div_iff₀ h, pow_add, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    rw [show 1 + (x - 1) = x by ring] at b
    linarith

/-- **Every deck, hand, threshold and failure rate.**  With `((1 + δ) / 2) ^ -L ≤ n - 1`, a card sits through about
`L` passes, and a cut saves at most `L` gaps. -/
theorem Script.Plays.faulty_gaps_ge {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (hn : 2 ≤ n)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) {L : ℕ}
    (hL : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1)) :
    (n - 1) * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ε)) ≤
      as.total Action.gapCount (newView n r) + L * as.total Action.cutCount (newView n r) := by
  classical
  set ρ := (1 + δ) / 2 with hρ
  have ρ0 : 0 < ρ := by positivity
  have hx : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ ρ0.ne'
  have x1 : 1 < ρ⁻¹ := (one_lt_inv₀ ρ0).mpr (by rw [hρ]; linarith)
  obtain ⟨J, hJ, e⟩ := exists_worn h0 h1.le hx h.legal
  have n1 : (1 : ℝ) ≤ n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set B := ρ⁻¹ ^ L / (ρ⁻¹ - 1)
  have B0 : 0 ≤ B := div_nonneg (by positivity) (by linarith)
  let W : List ℕ → ℝ := fun l => (#{g ∈ range (n - 1) | Adj l g} : ℕ)
  have Wm : ∀ l, W l ≤ (n - 1 : ℕ) := fun l => by
    exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))
  have law := (handled_faulty (n := n) h0 h1.le r as).isLaw h.legal
  have pairs : J (fun p => W (p.1 r')) ≤ 1 + (n - 1) * ε := by
    rw [e fun S => W (S r')]
    refine (law.le_avg h.ends (fun l => Nat.cast_nonneg _) Wm).trans ?_
    rw [avg_adj (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have : (0 : ℝ) ≤ 1 / n := by positivity
    have := mul_le_mul_of_nonneg_left hε (by linarith : (0 : ℝ) ≤ n - 1)
    change 1 - 1 / (n : ℝ) + (n - 1) * as.faultyTV δ n r r' ≤ _
    linarith
  have point : ∀ p, Truthful n (as.view (newView n r)) p →
      sumGaps (wearLoad ρ⁻¹ L) (as.view (newView n r)) p.2 ≤ B * W (p.1 r') := by
    intro p hp
    rw [sumGaps, sum_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length]
    simp only [W, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
    refine sum_le_sum fun g _ => ?_
    cases hg : p.2 r' g with
    | none => simp only [wearLoad]; split <;> simp [B0]
    | some k =>
      rw [ite_eq_left (hp.2 r' g (by simp [hg])), mul_one]
      exact wearLoad_top x1 L k
  have mass := hJ.mass L (by positivity)
  have top := (hJ.mean.mono _ _ point).trans_eq (hJ.mean.mul _ _)
  have top := top.trans (mul_le_mul_of_nonneg_left pairs B0)
  have B1 : B ≤ (n - 1) * ((1 + δ) / (1 - δ)) := by
    have d : (0 : ℝ) < 1 - δ := by linarith
    have e1 : ρ⁻¹ - 1 = (1 - δ) / (1 + δ) := by rw [hρ]; field_simp; ring
    have e2 : ρ⁻¹ ^ L ≤ n - 1 := by
      rw [inv_pow, inv_le_iff_one_le_mul₀' (by positivity)]; exact hL
    calc B ≤ (n - 1) / (ρ⁻¹ - 1) := div_le_div_of_nonneg_right e2 (by linarith)
      _ = _ := by rw [e1]; field_simp
  have ε0 : 0 ≤ ε := le_trans (by unfold Script.faultyTV; positivity) hε
  have := mul_le_mul_of_nonneg_right B1 (show 0 ≤ 1 + (n - 1) * ε by positivity)
  rw [Nat.cast_sub (by omega), Nat.cast_one] at mass
  linarith

/-- **Passes alone**, priced: a failed riffle costs as much as a good one. -/
theorem Script.Plays.faulty_time_ge [LT ι] [DecidableLT ι] {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (hn : 2 ≤ n) (hM : 1 ≤ cap) (h0 : 0 ≤ δ) (h1 : δ < 1) {ε : ℝ} (hε : as.faultyTV δ n r r' ≤ ε) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {L : ℕ} (hL : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1))
    (dear : ρ * L ≤ (x + y) * (cap - 1)) :
    ρ * ((n - 1) * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ε))) ≤
      (cap - 1) * (as.time (constant ρ x y c) n r : ℝ) := by
  have gaps := h.faulty_gaps_ge hn h0 h1 hε hL
  have pass : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      (cap - 1) * (as.total Action.passCount (newView n r) : ℕ) := by
    have : ((as.total Action.gapCount (newView n r) : ℕ) : ℝ) ≤
      ((cap - 1) * as.total Action.passCount (newView n r) : ℕ) := by exact_mod_cast gaps_le as _ h.legal
    rwa [Nat.cast_mul, Nat.cast_sub hM, Nat.cast_one] at this
  have price := (Rat.cast_le (K := ℝ)).mpr
    (h.time_constant_ge (ρ := ρ) (x := x) (y := y) (by omega) hc le_rfl)
  push_cast at price
  have hM' : (0 : ℝ) ≤ cap - 1 := by
    have : (1 : ℝ) ≤ cap := by exact_mod_cast hM
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left price hM')
  have dear := (Rat.cast_le (K := ℝ)).mpr dear
  push_cast at dear
  have one := mul_le_mul_of_nonneg_left (gaps.trans (add_le_add_left pass _)) (Rat.cast_nonneg (K := ℝ).mpr hρ)
  have two := mul_le_mul_of_nonneg_right dear (Nat.cast_nonneg (α := ℝ) (as.total Action.cutCount (newView n r)))
  linarith

/-- **One hand with failures, both directions.**  Let `q = (1 + δ) / 2` and `q ^ -L ≤ n - 1 < q ^ -(L + 1)`.
Riffling `2 L + 2 + k` times reaches `ε = q ^ k`, and no legal script gets there in less time than
`L - (1 + δ) / (1 - δ) · (1 + (n - 1) ε)` riffles, if a cut and a stack cost at least `L / (n - 1)` riffles. -/
theorem faulty_hand {n cap L : ℕ} (hn : 2 ≤ n) (hcap : n ≤ cap) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (low : 1 ≤ ((1 + δ) / 2) ^ L * (n - 1)) (high : ((1 + δ) / 2) ^ (L + 1) * (n - 1) ≤ 1) (k : ℕ) {ρ x y c : ℚ}
    (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * L ≤ (x + y) * (n - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap n 0 0 ∧ as.faultyTV δ n 0 0 ≤ ((1 + δ) / 2) ^ k ∧
      as.time (constant ρ x y c) n 0 = ρ * (2 * L + 2 + k)) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap n r r' →
      as.faultyTV δ n r r' ≤ ((1 + δ) / 2) ^ k →
        ρ * (L - (1 + δ) / (1 - δ) * (1 + (n - 1) * ((1 + δ) / 2) ^ k)) ≤
          (as.time (constant ρ x y c) n r : ℝ) := by
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have legal := riffles_legal (cap := cap) (0 : Fin 1) hn hcap (2 * L + 2 + k)
      (l := (List.range n).map some) (by simp)
    refine ⟨0, List.replicate (2 * L + 2 + k) (.riffle 0), ⟨legal.1, legal.2⟩,
      (faulty_riffles_tv 0 hn _ h0 h1.le).trans ?_, ?_⟩
    · set q := (1 + δ) / 2 with hq
      have q0 : 0 ≤ q := by positivity
      have sq : (q ^ (L + 1) * (n - 1)) * (q ^ (L + 1) * (n - 1)) ≤ 1 :=
        mul_le_one₀ high (mul_nonneg (by positivity) (by linarith)) high
      calc (n * (n - 1) / 2 * q ^ (2 * L + 2 + k) : ℝ)
          ≤ (n - 1) * (n - 1) * q ^ (2 * L + 2 + k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = (q ^ (L + 1) * (n - 1)) * (q ^ (L + 1) * (n - 1)) * q ^ k := by
            rw [show 2 * L + 2 + k = (L + 1) + (L + 1) + k by ring, pow_add, pow_add]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) sq
    · rw [Script.time, time_constant]
      have := one_hand_tally (n := n) (2 * L + 2 + k)
      rw [total_tally] at this
      simp only [Prod.mk.injEq] at this
      rw [this.1, this.2.1, this.2.2.1, this.2.2.2]; push_cast; ring
  · intro ι _ _ as r r' h tv
    have := h.cap_le.faulty_time_ge hn (by omega) h0 h1 tv hρ hc low dear
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < n - 1 by linarith)
    linarith

end Shufflemath.HumanTime
