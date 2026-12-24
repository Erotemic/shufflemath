module

public import Shufflemath.HumanTime.Survive

@[expose] public section

/-!
# Counting the pairs that nothing has separated

Next to the cards we carry one mark per gap: `some k` for a pair of the new deck that is still
together after `k` passes, `none` for every other gap.  A riffle keeps a mark iff the two letters agree, a
cut erases one, a stack none.  Three facts hold along every legal script (`Marked`):

* `place`: each gap has `E 2 ^ k ≤ 1`, so no gap collects survivors;
* `mass`: `E ∑ 2 ^ k (μ - k)` falls by at most the gaps riffled, and by `μ` per cut;
* `coins`: `E 2 ^ #(marks with k ≥ r) ≤ (1 + 2 ^ -r) ^ (n - 1)`, as for independent coins.
-/

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

/-! ### Marks -/

abbrev Marks (ι : Type*) := ι → ℕ → Option ℕ

/-- Marks of a pile of `s` cards after the word `w`. -/
def markRiffle (s : ℕ) (w : List Bool) (m : ℕ → Option ℕ) (g : ℕ) : Option ℕ :=
  if g + 1 < s ∧ Same w g then (m (src w g)).map (· + 1) else none

def markCut (i j : ι) (k : ℕ) (M : Marks ι) : Marks ι :=
  update (update M j fun g => M i (k + g)) i fun g => if g + 1 < k then M i g else none

def markStack (i j : ι) (s : ℕ) (M : Marks ι) : Marks ι :=
  update (update M i fun g => if g < s then M i g else M j (g - s)) j fun _ => none

/-- Marks tell the truth: a marked gap holds an original pair. -/
def Truthful (n : ℕ) (D : ι → List (Option ℕ)) (p : (ι → List ℕ) × Marks ι) : Prop :=
  Fits n p.1 D ∧ ∀ i g, p.2 i g ≠ none → Adj (p.1 i) g

/-- One action on cards and marks. -/
noncomputable def act (D : ι → List (Option ℕ)) :
    Action ι → ((ι → List ℕ) × Marks ι → ℝ) → (ι → List ℕ) × Marks ι → ℝ
  | .riffle i, f => fun p => coin (D i).length fun w =>
      f (update p.1 i (riffle w (p.1 i)), update p.2 i (markRiffle (D i).length w (p.2 i)))
  | .cut i j k, f => fun p => f (doCut i j k p.1, markCut i j k p.2)
  | .stack i j, f => fun p => f (doStack i j p.1, markStack i j (D i).length p.2)

variable {D : ι → List (Option ℕ)}

lemma adj_lt {l : List ℕ} {g : ℕ} (h : Adj l g) : g + 1 < l.length := by
  obtain ⟨x, -, h⟩ := h
  exact (List.getElem?_eq_some_iff.mp h).1

lemma Truthful.lt {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) {i : ι} {g : ℕ}
    (hg : p.2 i g ≠ none) : g + 1 < (D i).length := h.1.length i ▸ adj_lt (h.2 i g hg)

lemma Truthful.riffle {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) {i : ι} {w : List Bool}
    (hw : w.length = (D i).length) : Truthful n ((Action.riffle i).view D)
      (update p.1 i (HumanTime.riffle w (p.1 i)), update p.2 i (markRiffle (D i).length w (p.2 i))) := by
  have hl : w.length = (p.1 i).length := hw.trans (h.1.length i).symm
  refine ⟨h.1.riffle hl, fun x g hg => ?_⟩
  by_cases hx : x = i
  · subst hx
    simp only [update_self, markRiffle] at hg ⊢
    split at hg
    · rename_i c
      obtain ⟨y, h1, h2⟩ := h.2 x (src w g) (by simpa using hg)
      refine ⟨y, ?_, ?_⟩
      · rw [riffle_src hl (by omega), h1]
      · rw [riffle_src hl (by omega), src_succ (by omega) c.2, h2]
    · exact absurd rfl hg
  · simp only [update_of_ne hx] at hg ⊢
    exact h.2 x g hg

lemma Truthful.cut {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) {i j : ι} (hij : i ≠ j)
    (hj : D j = []) (k : ℕ) : Truthful n (doCut i j k D) (doCut i j k p.1, markCut i j k p.2) := by
  refine ⟨h.1.cut hij hj k, fun x g hg => ?_⟩
  by_cases hx : x = i
  · subst hx
    simp only [markCut, update_self] at hg
    split at hg
    · rename_i c
      simpa only [doCut_left, adj_take c] using h.2 x g hg
    · exact absurd rfl hg
  by_cases hy : x = j
  · subst hy
    simp only [markCut, update_of_ne hx, update_self] at hg
    simpa only [doCut_right hij, adj_drop] using h.2 i _ hg
  · simp only [markCut, update_of_ne hx, update_of_ne hy] at hg
    simpa only [doCut_other hx hy] using h.2 x g hg

lemma Truthful.stack {p : (ι → List ℕ) × Marks ι} (h : Truthful n D p) {i j : ι} (hij : i ≠ j) :
    Truthful n (doStack i j D) (doStack i j p.1, markStack i j (D i).length p.2) := by
  refine ⟨h.1.stack hij, fun x g hg => ?_⟩
  by_cases hy : x = j
  · subst hy; simp [markStack] at hg
  by_cases hx : x = i
  · subst hx
    simp only [markStack, update_of_ne hy, update_self] at hg
    have hl := h.1.length x
    simp only [doStack_left hij]
    split at hg
    · have a := h.2 x g hg
      exact (adj_append_left (adj_lt a)).mpr a
    · have a := h.2 j _ hg
      rw [show g = (p.1 x).length + (g - (D x).length) by omega]
      exact adj_append_right.mpr a
  · simp only [markStack, update_of_ne hx, update_of_ne hy] at hg
    simpa only [doStack_other hx hy] using h.2 x g hg

lemma Mean.act {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} (h : Mean (Truthful n D) J) {a : Action ι}
    (ha : a.Legal cap D) : Mean (Truthful n (a.view D)) fun f => J (act D a f) := by
  cases a with
  | riffle i =>
    refine ⟨fun f g => ?_, fun c f => ?_, ?_, fun f g hfg => h.mono _ _ fun p hp =>
      coin_mono fun w hw => hfg _ (hp.riffle hw)⟩
    · simp only [HumanTime.act, coin_add, h.add]
    · simp only [HumanTime.act, coin_mul, h.mul]
    · simpa only [HumanTime.act, coin_const] using h.one
  | cut i j k =>
    exact ⟨fun f g => h.add _ _, fun c f => h.mul _ _, h.one, fun f g hfg =>
      h.mono _ _ fun p hp => hfg _ (hp.cut ha.1 ha.2.1 k)⟩
  | stack i j =>
    exact ⟨fun f g => h.add _ _, fun c f => h.mul _ _, h.one, fun f g hfg =>
      h.mono _ _ fun p hp => hfg _ (hp.stack ha.1)⟩

/-! ### Sums and products over the gaps of a layout -/

@[to_additive]
lemma prod_split {β : Type*} [CommMonoid β] {i j : ι} (hij : i ≠ j) (F : ι → β) :
    ∏ x, F x = F i * F j * ∏ x ∈ (univ.erase i).erase j, F x := by
  rw [mul_assoc, mul_prod_erase _ _ (by simp [hij.symm]), mul_prod_erase _ _ (by simp)]

/-- Product of `H` over the marks of all gaps. -/
@[to_additive /-- Sum of `H` over the marks of all gaps. -/]
def prodGaps {β : Type*} [CommMonoid β] (H : Option ℕ → β) (D : ι → List (Option ℕ)) (M : Marks ι) : β :=
  ∏ i, ∏ g ∈ range ((D i).length - 1), H (M i g)

@[to_additive]
lemma prodGaps_cut {β : Type*} [CommMonoid β] (H : Option ℕ → β) (M : Marks ι) {i j : ι} {k : ℕ}
    (hij : i ≠ j) (hj : D j = []) (hk : 0 < k) (hk' : k < (D i).length) :
    prodGaps H D M = prodGaps H (doCut i j k D) (markCut i j k M) * H (M i (k - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, (D i).length = k + 1 + (t + 1) := ⟨(D i).length - (k + 2), by omega⟩
  rw [prodGaps, prodGaps, prod_split hij, prod_split hij]
  have rest : ∏ x ∈ (univ.erase i).erase j, ∏ g ∈ range ((doCut i j (k + 1) D x).length - 1),
      H (markCut i j (k + 1) M x g) =
        ∏ x ∈ (univ.erase i).erase j, ∏ g ∈ range ((D x).length - 1), H (M x g) :=
    prod_congr rfl fun x hx => by
      simp only [mem_erase, mem_univ, and_true] at hx
      simp only [doCut_other hx.2 hx.1, markCut, update_of_ne hx.2, update_of_ne hx.1]
  have top : ∏ g ∈ range ((doCut i j (k + 1) D i).length - 1), H (markCut i j (k + 1) M i g) =
      ∏ g ∈ range k, H (M i g) := by
    rw [doCut_left, List.length_take, ht, Nat.min_eq_left (by omega), Nat.add_sub_cancel]
    refine prod_congr rfl fun g hg => ?_
    have := mem_range.mp hg
    simp [markCut, this]
  have bot : ∏ g ∈ range ((doCut i j (k + 1) D j).length - 1), H (markCut i j (k + 1) M j g) =
      ∏ g ∈ range t, H (M i (k + 1 + g)) := by
    rw [doCut_right hij, List.length_drop, ht, show k + 1 + (t + 1) - (k + 1) - 1 = t by omega]
    exact prod_congr rfl fun g _ => by simp [markCut, hij.symm]
  rw [rest, top, bot, ht, hj, show k + 1 + (t + 1) - 1 = k + 1 + t by omega, prod_range_add,
    prod_range_succ]
  simp only [List.length_nil, Nat.zero_sub, range_zero, prod_empty, mul_one, Nat.add_sub_cancel]
  simp only [mul_assoc, mul_comm, mul_left_comm]

@[to_additive]
lemma prodGaps_stack {β : Type*} [CommMonoid β] (H : Option ℕ → β) (M : Marks ι) {i j : ι}
    (hij : i ≠ j) (hi : D i ≠ []) (hj : D j ≠ []) (last : H (M i ((D i).length - 1)) = 1) :
    prodGaps H (doStack i j D) (markStack i j (D i).length M) = prodGaps H D M := by
  have a := List.length_pos_of_ne_nil hi
  have b := List.length_pos_of_ne_nil hj
  rw [prodGaps, prodGaps, prod_split hij, prod_split hij]
  have rest : ∏ x ∈ (univ.erase i).erase j, ∏ g ∈ range ((doStack i j D x).length - 1),
      H (markStack i j (D i).length M x g) =
        ∏ x ∈ (univ.erase i).erase j, ∏ g ∈ range ((D x).length - 1), H (M x g) :=
    prod_congr rfl fun x hx => by
      simp only [mem_erase, mem_univ, and_true] at hx
      simp only [doStack_other hx.2 hx.1, markStack, update_of_ne hx.2, update_of_ne hx.1]
  have top : ∏ g ∈ range ((doStack i j D i).length - 1), H (markStack i j (D i).length M i g) =
      (∏ g ∈ range ((D i).length - 1), H (M i g)) * ∏ g ∈ range ((D j).length - 1), H (M j g) := by
    rw [doStack_left hij, List.length_append,
      show (D i).length + (D j).length - 1 = (D i).length + ((D j).length - 1) by omega,
      prod_range_add]
    congr 1
    · conv_lhs => rw [show (D i).length = (D i).length - 1 + 1 by omega, prod_range_succ]
      rw [show (D i).length - 1 + 1 = (D i).length by omega]
      have e : ∀ g < (D i).length, markStack i j (D i).length M i g = M i g := fun g hg => by
        simp [markStack, hij, hg]
      rw [e _ (by omega), last, mul_one]
      exact prod_congr rfl fun g hg => by rw [e g (by have := mem_range.mp hg; omega)]
    · exact prod_congr rfl fun g _ => by simp [markStack, hij]
  rw [rest, top, doStack_right]
  simp

/-! ### One riffle -/

lemma coin_mark {m g : ℕ} (hg : g < m) (H : Option ℕ → ℝ) (h0 : H none = 0) (M : ℕ → Option ℕ) :
    coin (m + 1) (fun w => H (markRiffle (m + 1) w M g)) =
      coin m (fun w => H ((M (src w g)).map (· + 1))) / 2 := by
  have e := coin_same hg fun w => H ((M (src w g)).map (· + 1))
  have e' : coin m (fun w => H ((M (src (dup g w) g)).map (· + 1))) =
      coin m fun w => H ((M (src w g)).map (· + 1)) :=
    coin_congr fun w hw => by rw [src_dup_self (by omega)]
  rw [← e', ← e]
  refine coin_congr fun w _ => ?_
  simp only [markRiffle, Nat.add_lt_add_iff_right, hg, true_and]
  split <;> simp [h0]

lemma coin_mark_sum (m : ℕ) (H : Option ℕ → ℝ) (h0 : H none = 0) (M : ℕ → Option ℕ) :
    coin (m + 1) (fun w => ∑ g ∈ range m, H (markRiffle (m + 1) w M g)) =
      (∑ g ∈ range m, H ((M g).map (· + 1))) / 2 := by
  rw [coin_sum, sum_congr rfl fun g hg => coin_mark (mem_range.mp hg) H h0 M, ← Finset.sum_div, ← coin_sum,
    coin_congr fun w hw => sum_src hw fun g => H ((M g).map (· + 1)), coin_const]

lemma coin_mark_prod (m : ℕ) (H : Option ℕ → ℝ) (h0 : H none = 1) (M : ℕ → Option ℕ) :
    coin (m + 1) (fun w => ∏ g ∈ range m, H (markRiffle (m + 1) w M g)) =
      ∏ g ∈ range m, (1 + H ((M g).map (· + 1))) / 2 := by
  rw [prod_range, ← coin_survive m fun g => H ((M g).map (· + 1))]
  refine coin_congr fun w _ => ?_
  rw [prod_range]
  refine prod_congr rfl fun g _ => ?_
  simp only [markRiffle, survivor, Nat.add_lt_add_iff_right, g.isLt, true_and]
  split <;> simp [h0]

/-! ### Three facts along a script -/

/-- `2 ^ k` for a living pair. -/
def pairWeight : Option ℕ → ℝ
  | none => 0
  | some k => 2 ^ k

def massOf (μ : ℝ) : Option ℕ → ℝ
  | none => 0
  | some k => 2 ^ k * (μ - k)

/-- Mean of `2 ^ (alive after r passes)` for a pair that has seen `k`. -/
noncomputable def hope (r : ℕ) : Option ℕ → ℝ
  | none => 1
  | some k => 1 + (1 / 2) ^ (r - k)

lemma one_le_hope (r : ℕ) (o : Option ℕ) : 1 ≤ hope r o := by
  cases o <;> simp [hope]

lemma hope_step (r : ℕ) (o : Option ℕ) : (1 + hope r (o.map (· + 1))) / 2 ≤ hope r o := by
  cases o with
  | none => simp [hope]
  | some k =>
    simp only [hope, Option.map_some]
    rcases Nat.lt_or_ge k r with h | h
    · rw [show r - k = r - (k + 1) + 1 by omega, pow_succ]; linarith
    · rw [show r - k = 0 by omega, show r - (k + 1) = 0 by omega]; norm_num

lemma mass_step (μ : ℝ) (o : Option ℕ) :
    massOf μ (o.map (· + 1)) / 2 = massOf μ o - pairWeight o := by
  cases o with
  | none => simp [massOf, pairWeight]
  | some k => simp only [massOf, pairWeight, Option.map_some, pow_succ]; push_cast; ring

/-- `G` gaps have been riffled and `C` cuts made. -/
structure Marked (n : ℕ) (J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ) (D : ι → List (Option ℕ))
    (G C : ℕ) : Prop where
  mean : Mean (Truthful n D) J
  place : ∀ i g, J (fun p => pairWeight (p.2 i g)) ≤ 1
  mass : ∀ μ : ℝ, 0 ≤ μ →
    μ * (n - 1 : ℕ) ≤ J (fun p => sumGaps (massOf μ) D p.2) + G + μ * C
  coins : ∀ r, J (fun p => prodGaps (hope r) D p.2) ≤ (1 + (1 / 2) ^ r) ^ (n - 1)

omit [DecidableEq ι] in
lemma prodGaps_nonneg (r : ℕ) (D : ι → List (Option ℕ)) (M : Marks ι) : 0 ≤ prodGaps (hope r) D M :=
  prod_nonneg fun _ _ => prod_nonneg fun _ _ => zero_le_one.trans (one_le_hope r _)

lemma massOf_le (μ : ℝ) (o : Option ℕ) : massOf μ o ≤ μ * pairWeight o := by
  cases o with
  | none => simp [massOf, pairWeight]
  | some k =>
    simp only [massOf, pairWeight]
    have : (0 : ℝ) ≤ 2 ^ k * k := by positivity
    linarith

lemma pairWeight_map (o : Option ℕ) : pairWeight (o.map (· + 1)) / 2 = pairWeight o := by
  cases o <;> simp [pairWeight, pow_succ]

variable {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} {G C : ℕ}

lemma Marked.stack (h : Marked n J D G C) {i j : ι} (ha : (Action.stack i j).Legal cap D) :
    Marked n (fun f => J (act D (.stack i j) f)) (doStack i j D) G C := by
  have last : ∀ p, Truthful n D p → p.2 i ((D i).length - 1) = none := fun p hp => by
    by_contra e
    have := hp.lt e
    have := List.length_pos_of_ne_nil ha.2.1
    omega
  refine ⟨h.mean.act ha, fun x g => ?_, fun μ hμ => ?_, fun r => ?_⟩
  · simp only [act, markStack]
    by_cases hy : x = j
    · subst hy; simp [pairWeight, h.mean.const]
    by_cases hx : x = i
    · subst hx
      simp only [update_of_ne hy, update_self]
      split <;> exact h.place _ _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place x g
  · refine (h.mass μ hμ).trans_eq ?_
    congr 2
    exact h.mean.congr fun p hp => (sumGaps_stack _ _ ha.1 ha.2.1 ha.2.2 (by rw [last p hp]; rfl)).symm
  · refine Eq.trans_le ?_ (h.coins r)
    exact h.mean.congr fun p hp => prodGaps_stack _ _ ha.1 ha.2.1 ha.2.2 (by rw [last p hp]; rfl)

lemma Marked.cut (h : Marked n J D G C) {i j : ι} {k : ℕ} (ha : (Action.cut i j k).Legal cap D) :
    Marked n (fun f => J (act D (.cut i j k) f)) (doCut i j k D) G (C + 1) := by
  obtain ⟨hij, hj, hk, hk'⟩ := ha
  refine ⟨h.mean.act (cap := cap) (a := .cut i j k) ⟨hij, hj, hk, hk'⟩, fun x g => ?_, fun μ hμ => ?_,
    fun r => ?_⟩
  · simp only [act, markCut]
    by_cases hx : x = i
    · subst hx
      simp only [update_self]
      split
      · exact h.place _ _
      · simp [pairWeight, h.mean.const]
    by_cases hy : x = j
    · subst hy; simp only [update_of_ne hx, update_self]; exact h.place i _
    · simp only [update_of_ne hx, update_of_ne hy]; exact h.place x g
  · have e := h.mean.congr fun p _ => sumGaps_cut (massOf μ) p.2 hij hj hk hk'
    rw [h.mean.add] at e
    have lost : J (fun p => massOf μ (p.2 i (k - 1))) ≤ μ := by
      refine (h.mean.mono _ _ fun p _ => massOf_le μ _).trans ?_
      rw [h.mean.mul]
      exact mul_le_of_le_one_right hμ (h.place _ _)
    have := h.mass μ hμ
    simp only [act]
    push_cast
    linarith
  · refine le_trans (h.mean.mono _ _ fun p _ => ?_) (h.coins r)
    simp only [act]
    rw [prodGaps_cut (hope r) p.2 hij hj hk hk']
    exact le_mul_of_one_le_right (prodGaps_nonneg _ _ _) (one_le_hope r _)

lemma Marked.riffle (h : Marked n J D G C) {i : ι} (ha : (Action.riffle i).Legal cap D) :
    Marked n (fun f => J (act D (.riffle i) f)) ((Action.riffle i).view D)
      (G + ((D i).length - 1)) C := by
  obtain ⟨m, hm⟩ : ∃ m, (D i).length = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by have := ha.1; omega)).symm⟩
  have len : ∀ x, ((Action.riffle i).view D x).length = (D x).length := by
    intro x; by_cases hx : x = i <;> simp [Action.view, hx]
  refine ⟨h.mean.act ha, fun x g => ?_, fun μ hμ => ?_, fun r => ?_⟩
  · simp only [act]
    by_cases hx : x = i
    · subst hx
      simp only [update_self, hm]
      by_cases hg : g < m
      · have each : ∀ M : ℕ → Option ℕ, coin (m + 1) (fun w => pairWeight (markRiffle (m + 1) w M g)) =
            coin m fun w => pairWeight (M (src w g)) := by
          intro M
          rw [coin_mark hg _ rfl, div_eq_inv_mul, ← coin_mul]
          exact coin_congr fun w _ => by rw [← div_eq_inv_mul, pairWeight_map]
        simp only [each]
        rw [h.mean.coin]
        exact (coin_mono fun w _ => h.place x _).trans_eq (coin_const m 1)
      · simp [markRiffle, hg, pairWeight, coin_const, h.mean.const]
    · simp only [update_of_ne hx, coin_const]; exact h.place x g
  · have e : ∀ p : (ι → List ℕ) × Marks ι,
        act D (.riffle i) (fun p => sumGaps (massOf μ) ((Action.riffle i).view D) p.2) p =
          sumGaps (massOf μ) D p.2 + -1 * ∑ g ∈ range m, pairWeight (p.2 i g) := by
      intro p
      simp only [act, sumGaps, len]
      rw [← add_sum_erase _ _ (mem_univ i), hm]
      have rest : ∀ w, ∑ x ∈ univ.erase i, ∑ g ∈ range ((D x).length - 1),
          massOf μ (update p.2 i (markRiffle (m + 1) w (p.2 i)) x g) =
            ∑ x ∈ univ.erase i, ∑ g ∈ range ((D x).length - 1), massOf μ (p.2 x g) := fun w =>
        sum_congr rfl fun x hx => by simp only [update_of_ne (ne_of_mem_erase hx)]
      rw [coin_congr fun w _ => by rw [← add_sum_erase _ _ (mem_univ i), rest w, hm]]
      simp only [update_self, Nat.add_sub_cancel]
      rw [coin_add, coin_const, coin_mark_sum m _ rfl, Finset.sum_div,
        sum_congr rfl fun g _ => mass_step μ (p.2 i g), sum_sub_distrib]
      ring
    have used : J (fun p => ∑ g ∈ range m, pairWeight (p.2 i g)) ≤ m := by
      rw [h.mean.sum]
      exact (sum_le_sum fun g _ => h.place i g).trans_eq (by simp)
    have := h.mass μ hμ
    rw [h.mean.congr fun p _ => e p, h.mean.add, h.mean.mul, hm]
    push_cast [Nat.add_sub_cancel]
    linarith
  · refine le_trans (h.mean.mono _ _ fun p _ => ?_) (h.coins r)
    simp only [act, prodGaps, len]
    rw [← mul_prod_erase _ _ (mem_univ i), hm]
    have rest : ∀ w, ∏ x ∈ univ.erase i, ∏ g ∈ range ((D x).length - 1),
        hope r (update p.2 i (markRiffle (m + 1) w (p.2 i)) x g) =
          ∏ x ∈ univ.erase i, ∏ g ∈ range ((D x).length - 1), hope r (p.2 x g) := fun w =>
      prod_congr rfl fun x hx => by simp only [update_of_ne (ne_of_mem_erase hx)]
    rw [coin_congr fun w _ => by rw [← mul_prod_erase _ _ (mem_univ i), rest w, hm, mul_comm]]
    simp only [update_self, Nat.add_sub_cancel]
    rw [coin_mul, coin_mark_prod m _ rfl, mul_comm]
    refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun g _ => ?_) fun g _ => hope_step r _)
      (prod_nonneg fun _ _ => prod_nonneg fun _ _ => zero_le_one.trans (one_le_hope r _))
    have := one_le_hope r ((p.2 i g).map (· + 1))
    linarith

/-- Every legal script has marks, and they do not disturb the cards. -/
theorem exists_marks {as : Script ι} {r : ι} (h : as.Legal cap (newView n r)) :
    ∃ J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ,
      Marked n J (as.view (newView n r)) (as.total Action.gapCount (newView n r))
        (as.total Action.cutCount (newView n r)) ∧
      ∀ f : (ι → List ℕ) → ℝ, J (fun p => f p.1) = as.expect f (newDeck n r) := by
  induction as using List.reverseRecOn with
  | nil =>
    set M : Marks ι := fun i g => if i = r ∧ g + 1 < n then some 0 else none
    have only : ∀ i ≠ r, ((newView n r i).length - 1) = 0 := fun i hi => by simp [onePile_other hi]
    have size : (newView n r r).length = n := by simp [onePile_same]
    have here : ∀ g ∈ range (n - 1), M r g = some 0 := fun g hg => by
      have := mem_range.mp hg
      simp [M, show g + 1 < n by omega]
    refine ⟨fun f => f (newDeck n r, M), ⟨⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h =>
      h _ ⟨fits_start n r, fun i g hg => ?_⟩⟩, fun i g => ?_, fun μ _ => ?_, fun q => ?_⟩, fun f => rfl⟩
    · simp only [M] at hg
      split at hg
      · rename_i c
        rw [c.1]
        change Adj (onePile r (List.range n) r) g
        rw [onePile_same]
        exact ⟨g, List.getElem?_range (by omega), List.getElem?_range (by omega)⟩
      · exact absurd rfl hg
    · simp only [M]; split <;> simp [pairWeight]
    · simp only [Script.view, sumGaps, Script.total]
      rw [sum_eq_single r (fun i _ hi => by rw [only i hi]; simp) (by simp), size,
        sum_congr rfl fun g hg => by rw [here g hg]]
      simp [massOf, mul_comm]
    · simp only [Script.view, prodGaps]
      rw [prod_eq_single r (fun i _ hi => by rw [only i hi]; simp) (by simp), size,
        prod_congr rfl fun g hg => by rw [here g hg]]
      simp [hope]
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    obtain ⟨J, hJ, e⟩ := ih h.1
    refine ⟨fun f => J (act (Script.view as (newView n r)) a f), ?_, fun f => ?_⟩
    · rw [Script.view_snoc, Script.total_snoc, Script.total_snoc]
      cases a with
      | riffle i => exact hJ.riffle h.2
      | cut i j k => exact hJ.cut h.2
      | stack i j => exact hJ.stack h.2
    · rw [Script.expect_snoc, ← e]
      refine hJ.mean.congr fun p hp => ?_
      cases a with
      | riffle i => simp only [act, Action.expect, hp.1.length i]
      | cut i j k => rfl
      | stack i j => rfl

/-! ### The end of a script -/

section finish

variable {as : Script ι} {r r' : ι}

/-- A statistic between 0 and `m` moves by at most `m` times the TV distance. -/
lemma Script.Plays.expect_le (h : as.Plays cap n r r') {m : ℝ} {f : List ℕ → ℝ}
    (f0 : ∀ l, 0 ≤ f l) (fm : ∀ l, f l ≤ m) :
    as.expect (fun S => f (S r')) (newDeck n r) ≤
      (∑ σ : Equiv.Perm (Fin n), f (deck σ)) / n.factorial + m * as.tv n r r' := by
  rw [h.expect_eq_sum f]
  have key : ∀ σ : Equiv.Perm (Fin n), as.prob r r' σ * f (deck σ) ≤ f (deck σ) * (1 / n.factorial) +
      m * ((|as.prob r r' σ - 1 / n.factorial| + (as.prob r r' σ - 1 / n.factorial)) / 2) := by
    intro σ
    have h1 := neg_abs_le (as.prob r r' σ - 1 / n.factorial)
    have h2 := le_abs_self (as.prob r r' σ - 1 / n.factorial)
    set x := as.prob r r' σ - 1 / n.factorial with hx
    have : as.prob r r' σ = x + 1 / n.factorial := by rw [hx]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left (show x ≤ (|x| + x) / 2 by linarith) (f0 (deck σ))
    have := mul_le_mul_of_nonneg_right (fm (deck σ)) (show 0 ≤ (|x| + x) / 2 by linarith)
    linarith
  refine (sum_le_sum fun σ _ => key σ).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← Finset.sum_div, sum_add_distrib, h.sum_prob_sub,
    Script.tv]
  ring

open Classical in
/-- Pairs still together after `q` passes or more. -/
noncomputable def lateGaps (q : ℕ) (M : ℕ → Option ℕ) (n : ℕ) : Finset ℕ := {g ∈ range (n - 1) | ∃ k ≥ q, M g = some k}

/-- Few pairs survive `q` passes: near uniform about one pair is together, whatever `ε`. -/
lemma Script.Plays.lateGaps_le (h : as.Plays cap n r r') (hn : 0 < n)
    {J : ((ι → List ℕ) × Marks ι → ℝ) → ℝ} {G C : ℕ} (hJ : Marked n J (as.view (newView n r)) G C)
    (e : ∀ f : (ι → List ℕ) → ℝ, J (fun p => f p.1) = as.expect f (newDeck n r)) (q m : ℕ) :
    J (fun p => (#(lateGaps q (p.2 r') n) : ℝ)) ≤
      1 - 1 / n + m * as.tv n r r' + (1 + (1 / 2) ^ q) ^ (n - 1) / 2 ^ (m + 1) := by
  classical
  let W : List ℕ → ℕ := fun l => #{g ∈ range (n - 1) | Adj l g}
  have cut : ∀ p, Truthful n (as.view (newView n r)) p → (#(lateGaps q (p.2 r') n) : ℝ) ≤
      min (W (p.1 r') : ℝ) m + prodGaps (hope q) (as.view (newView n r)) p.2 / 2 ^ (m + 1) := by
    intro p hp
    set N := #(lateGaps q (p.2 r') n)
    have hW : N ≤ W (p.1 r') := card_le_card fun g hg => by
      simp only [lateGaps, mem_filter] at hg ⊢
      obtain ⟨h1, k, -, hk⟩ := hg
      exact ⟨h1, hp.2 r' g (by simp [hk])⟩
    have hP : (2 : ℝ) ^ N ≤ prodGaps (hope q) (as.view (newView n r)) p.2 := by
      rw [prodGaps, prod_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length]
      calc (2 : ℝ) ^ N = ∏ g ∈ range (n - 1), if ∃ k ≥ q, p.2 r' g = some k then 2 else 1 := by
            rw [prod_ite]; simp [N, lateGaps]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by split <;> norm_num) fun g _ => by
            split
            · rename_i c
              obtain ⟨k, hk, hg⟩ := c
              rw [hg, hope, show q - k = 0 by omega]; norm_num
            · exact one_le_hope q _
    have hN : (N : ℝ) ≤ min (N : ℝ) m + 2 ^ N / 2 ^ (m + 1) := by
      rcases le_total N m with c | c
      · rw [min_eq_left (by exact_mod_cast c)]
        have : (0 : ℝ) ≤ 2 ^ N / 2 ^ (m + 1) := by positivity
        linarith
      · rw [min_eq_right (by exact_mod_cast c)]
        obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le c
        have : (t : ℝ) ≤ 2 ^ t / 2 := by
          rcases t with _ | t
          · norm_num
          · have := Nat.lt_two_pow_self (n := t)
            have : (t : ℝ) + 1 ≤ 2 ^ t := by exact_mod_cast this
            rw [pow_succ]; push_cast; linarith
        rw [ht, pow_add, pow_succ, mul_div_mul_left _ _ (by positivity)]
        push_cast; linarith
    refine hN.trans (add_le_add (min_le_min_right _ (by exact_mod_cast hW)) ?_)
    gcongr
  refine (hJ.mean.mono _ _ cut).trans ?_
  simp only [div_eq_mul_inv _ ((2 : ℝ) ^ (m + 1))]
  rw [hJ.mean.add, e fun S => min (W (S r') : ℝ) m]
  simp only [mul_comm _ ((2 : ℝ) ^ (m + 1))⁻¹]
  rw [hJ.mean.mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hJ.coins q) (by positivity))
  refine (h.expect_le (f := fun l => min (W l : ℝ) m) (fun l => by positivity)
    fun l => min_le_right _ _).trans (add_le_add_left ?_ _)
  calc (∑ σ : Equiv.Perm (Fin n), min (W (deck σ) : ℝ) m) / n.factorial
      ≤ (∑ σ : Equiv.Perm (Fin n), (W (deck σ) : ℝ)) / n.factorial := by
        gcongr; exact min_le_left _ _
    _ = ∑ g ∈ range (n - 1),
        (#{σ : Equiv.Perm (Fin n) | Adj (deck σ) g} : ℝ) / n.factorial := by
        simp only [W, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [sum_comm, Finset.sum_div]
    _ = ∑ g ∈ range (n - 1), (1 : ℝ) / n := sum_congr rfl fun g hg =>
        card_adj_deck (by have := mem_range.mp hg; omega)
    _ = 1 - 1 / n := by
        have : (n : ℝ) ≠ 0 := by positivity
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hn]; field_simp; push_cast; ring

/-- **Lower bound for the passes.**  Any weights `ℓ` with `2 ^ k (μ - k) ≤ ∑ q ≤ k, ℓ q` do. -/
theorem Script.Plays.survivors (h : as.Plays cap n r r') (hn : 0 < n) {ε : ℝ} (hε : as.tv n r r' ≤ ε)
    (μ R : ℕ) (ℓ : ℕ → ℝ) (m : ℕ → ℕ) (hℓ : ∀ q < R, 0 ≤ ℓ q)
    (hμ : ∀ k : ℕ, (2 : ℝ) ^ k * (μ - k) ≤ ∑ q ∈ range R, if q ≤ k then ℓ q else 0) :
    (μ : ℝ) * (n - 1 : ℕ) ≤ ∑ q ∈ range R,
        ℓ q * (1 - 1 / n + m q * ε + (1 + (1 / 2) ^ q) ^ (n - 1) / 2 ^ (m q + 1)) +
      as.total Action.gapCount (newView n r) + μ * as.total Action.cutCount (newView n r) := by
  classical
  obtain ⟨J, hJ, e⟩ := exists_marks h.legal
  refine (hJ.mass μ (by positivity)).trans (add_le_add_left (add_le_add_left ?_ _) _)
  have point : ∀ p : (ι → List ℕ) × Marks ι, sumGaps (massOf μ) (as.view (newView n r)) p.2 ≤
      ∑ q ∈ range R, ℓ q * (#(lateGaps q (p.2 r') n) : ℝ) := by
    intro p
    rw [sumGaps, sum_eq_single r' (fun i _ hi => by rw [h.ends i hi]; simp) (by simp), h.length]
    simp only [lateGaps, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun g _ => ?_
    cases hg : p.2 r' g with
    | none => simp [massOf]
    | some k =>
      refine (hμ k).trans_eq (sum_congr rfl fun q _ => ?_)
      by_cases c : q ≤ k <;> simp [c]
  refine (hJ.mean.mono _ _ fun p _ => point p).trans ?_
  rw [hJ.mean.sum]
  refine sum_le_sum fun q hq => ?_
  rw [hJ.mean.mul]
  refine mul_le_mul_of_nonneg_left ((h.lateGaps_le hn hJ e q (m q)).trans ?_) (hℓ q (mem_range.mp hq))
  gcongr

/-- Weights that fit `2 ^ k (ν + 2 - k)`, which grows up to `k = ν` and is at most `2 ^ (ν + 1)`. -/
def tariff (ν q : ℕ) : ℚ := if q = 0 then ν + 2 else 2 ^ (q - 1) * (ν + 1 - q)

lemma sum_tariff (ν k : ℕ) :
    ∑ q ∈ range (k + 1), tariff ν q = 2 ^ k * (ν + 2 - k) := by
  induction k with
  | zero => simp [tariff]
  | succ k ih =>
    rw [sum_range_succ, ih, tariff, ite_eq_right (by omega), Nat.add_sub_cancel, pow_succ]
    push_cast; ring

lemma le_tariff (ν k : ℕ) : (2 : ℚ) ^ k * (ν + 2 - k) ≤
    ∑ q ∈ range (ν + 1), if q ≤ k then tariff ν q else 0 := by
  rcases Nat.lt_or_ge ν k with c | c
  · rw [sum_congr rfl fun q hq => ite_eq_left (by have := mem_range.mp hq; omega), sum_tariff]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt c
    have : (2 : ℚ) ^ (ν + t + 1) = 2 ^ ν * (2 * 2 ^ t) := by rw [pow_succ, pow_add]; ring
    rw [this, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    push_cast
    rcases t with _ | t
    · norm_num
    · have : (0 : ℚ) ≤ 2 * 2 ^ (t + 1) * t := by positivity
      push_cast; nlinarith
  · rw [← sum_tariff, ← sum_filter]
    refine (sum_congr ?_ fun _ _ => rfl).le
    ext q; simp only [mem_range, mem_filter]; omega

/-- What the survivors may weigh at the end, in rational numbers; `m q` is the `q`-th entry of `ms`. -/
def allowance (n : ℕ) (ε : ℚ) (ν : ℕ) (ms : List ℕ) : ℚ :=
  ∑ q ∈ range (ν + 1), tariff ν q *
    (1 - 1 / n + ms.getD q 0 * ε + (1 + (1 / 2) ^ q) ^ (n - 1) / 2 ^ (ms.getD q 0 + 1))

/-- A rational inequality on numbers gives a count of gaps and cuts. -/
theorem Script.Plays.gaps_gt (h : as.Plays cap n r r') (hn : 0 < n) {ε : ℚ} (hε : as.tv n r r' ≤ ε)
    (ν b : ℕ) (ms : List ℕ) (hb : allowance n ε ν ms + b < (ν + 2) * (n - 1 : ℕ)) :
    b < as.total Action.gapCount (newView n r) + (ν + 2) * as.total Action.cutCount (newView n r) := by
  have key := h.survivors hn hε (ν + 2) (ν + 1) (fun q => tariff ν q) (fun q => ms.getD q 0)
    (fun q hq => by
      have : (0 : ℚ) ≤ tariff ν q := by
        have : (q : ℚ) ≤ ν + 1 := by exact_mod_cast hq.le
        rw [tariff]; split <;> [positivity; exact mul_nonneg (by positivity) (by linarith)]
      exact_mod_cast this)
    (fun k => by
      have := (Rat.cast_le (K := ℝ)).mpr (le_tariff ν k)
      push_cast [Rat.cast_sum] at this ⊢
      exact this.trans_eq (sum_congr rfl fun q _ => by split <;> simp))
  by_contra hle
  have hb := (Rat.cast_lt (K := ℝ)).mpr hb
  have hle : ((as.total Action.gapCount (newView n r) + (ν + 2) *
    as.total Action.cutCount (newView n r) : ℕ) : ℝ) ≤ b := by exact_mod_cast not_lt.mp hle
  rw [allowance] at hb
  push_cast at hb hle key
  linarith

end finish

end Shufflemath.HumanTime
