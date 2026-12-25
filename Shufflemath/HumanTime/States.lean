module

public import Shufflemath.HumanTime.Script

@[expose] public section

/-!
# What a script can do to unriffled cards and to the pile count

Means over the states of a script (`IsLaw`), and two quantities along a legal script:

* `needed`: cuts still forced because unriffled cards sit in piles over the cap.
* `live`: number of nonempty piles.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function

variable {ι α : Type*} [DecidableEq ι] [Fintype ι]

/-! ### Two slots change, the rest stay -/

lemma sum_two {M : Type*} [AddCommMonoid M] {i j : ι} (hij : i ≠ j) {F G : ι → M}
    (h : ∀ x, x ≠ i → x ≠ j → F x = G x) :
    ∑ x, F x + (G i + G j) = ∑ x, G x + (F i + F j) := by
  have split : ∀ H : ι → M, ∑ x, H x = H i + (H j + ∑ x ∈ (Finset.univ.erase i).erase j, H x) := by
    intro H
    rw [Finset.add_sum_erase _ _ (by simp [hij.symm]), Finset.add_sum_erase _ _ (by simp)]
  have e : ∑ x ∈ (Finset.univ.erase i).erase j, F x = ∑ x ∈ (Finset.univ.erase i).erase j, G x :=
    Finset.sum_congr rfl fun x hx => by
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      exact h x hx.2 hx.1
  rw [split F, split G, e]
  abel

section slots
variable {i j : ι} {k : ℕ} {S : ι → List α}

@[simp] lemma doCut_left : doCut i j k S i = (S i).take k := by simp [doCut]
lemma doCut_right (h : i ≠ j) : doCut i j k S j = (S i).drop k := by simp [doCut, h.symm]
lemma doCut_other {x : ι} (hi : x ≠ i) (hj : x ≠ j) : doCut i j k S x = S x := by
  simp [doCut, hi, hj]
lemma doStack_left (h : i ≠ j) : doStack i j S i = S i ++ S j := by simp [doStack, h]
@[simp] lemma doStack_right : doStack i j S j = [] := by simp [doStack]
lemma doStack_other {x : ι} (hi : x ≠ i) (hj : x ≠ j) : doStack i j S x = S x := by
  simp [doStack, hi, hj]

end slots

/-! ### States that agree with what is known -/

/-- `S` has the pile sizes of `D`, holds its known cards, and is an `n`-card deck. -/
structure Fits (n : ℕ) (S : ι → List ℕ) (D : ι → List (Option ℕ)) : Prop where
  known : ∀ i, List.Forall₂ (fun c o => ∀ x, o = some x → c = x) (S i) (D i)
  cards : ∑ i, (S i : Multiset ℕ) = Multiset.range n

variable {n : ℕ} {S : ι → List ℕ} {D : ι → List (Option ℕ)}

lemma Fits.length (h : Fits n S D) (i : ι) : (S i).length = (D i).length := (h.known i).length_eq

lemma forall₂_none {l : List ℕ} {m : ℕ} (h : l.length = m) :
    List.Forall₂ (fun c o => ∀ x : ℕ, o = some x → c = x) l (List.replicate m none) := by
  subst h
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons (by simp) ih

lemma Fits.perm (h : Fits n S D) {i : ι} {l : List ℕ} (hl : l.Perm (S i)) :
    Fits n (update S i l) ((Action.riffle i).view D) where
  known x := by
    by_cases hx : x = i
    · subst hx; simpa [Action.view] using forall₂_none (by rw [hl.length_eq, h.length])
    · simpa [Action.view, hx] using h.known x
  cards := by
    rw [← h.cards]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = i
    · subst hx; simpa using hl
    · simp [hx]

lemma Fits.riffle (h : Fits n S D) {i : ι} {w : List Bool} (hw : w.length = (S i).length) :
    Fits n (update S i (HumanTime.riffle w (S i))) ((Action.riffle i).view D) := h.perm (riffle_perm hw)

lemma Fits.cut (h : Fits n S D) {i j : ι} (hij : i ≠ j) (hj : D j = []) (k : ℕ) :
    Fits n (doCut i j k S) (doCut i j k D) where
  known x := by
    by_cases hx : x = i
    · subst hx; simpa using List.forall₂_take k (h.known x)
    by_cases hy : x = j
    · subst hy; simpa [doCut_right hij] using List.forall₂_drop k (h.known i)
    · simpa [doCut_other hx hy] using h.known x
  cards := by
    have hS : S j = [] := by simpa [hj] using h.length j
    have := sum_two hij (F := fun x => (doCut i j k S x : Multiset ℕ)) (G := fun x => (S x : _))
      fun x hx hy => by simp [doCut_other hx hy]
    simp only [doCut_left, doCut_right hij, hS, Multiset.coe_add, List.take_append_drop,
      List.append_nil] at this
    rw [← h.cards]; exact add_right_cancel this

lemma Fits.stack (h : Fits n S D) {i j : ι} (hij : i ≠ j) :
    Fits n (doStack i j S) (doStack i j D) where
  known x := by
    by_cases hx : x = i
    · subst hx; simpa [doStack_left hij] using List.rel_append (h.known x) (h.known j)
    by_cases hy : x = j
    · subst hy; simp
    · simpa [doStack_other hx hy] using h.known x
  cards := by
    have := sum_two hij (F := fun x => (doStack i j S x : Multiset ℕ)) (G := fun x => (S x : _))
      fun x hx hy => by simp [doStack_other hx hy]
    simp only [doStack_left hij, doStack_right, Multiset.coe_add, List.append_nil] at this
    rw [← h.cards]; exact add_right_cancel this

/-! ### Laws as expectation functionals -/

/-- `T` is a mean over things that satisfy `P`. -/
structure Mean {α : Type*} (P : α → Prop) (T : (α → ℝ) → ℝ) : Prop where
  add : ∀ f g, T (fun x => f x + g x) = T f + T g
  mul : ∀ (c : ℝ) f, T (fun x => c * f x) = c * T f
  one : T (fun _ => 1) = 1
  mono : ∀ f g, (∀ x, P x → f x ≤ g x) → T f ≤ T g

namespace Mean

variable {α : Type*} {P : α → Prop} {T : (α → ℝ) → ℝ}

lemma congr (h : Mean P T) {f g : α → ℝ} (e : ∀ x, P x → f x = g x) : T f = T g :=
  le_antisymm (h.mono _ _ fun x hx => (e x hx).le) (h.mono _ _ fun x hx => (e x hx).ge)

lemma const (h : Mean P T) (c : ℝ) : T (fun _ => c) = c := by simpa [h.one] using h.mul c fun _ => 1

lemma zero (h : Mean P T) : T (fun _ => 0) = 0 := h.const 0

lemma sum (h : Mean P T) {κ : Type*} (t : Finset κ) (f : κ → α → ℝ) :
    T (fun x => ∑ y ∈ t, f y x) = ∑ y ∈ t, T (f y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h.const 0
  | insert a t ha ih => simp only [Finset.sum_insert ha, h.add, ih]

lemma coin (h : Mean P T) (s : ℕ) (f : List Bool → α → ℝ) :
    T (fun x => HumanTime.coin s fun w => f w x) = HumanTime.coin s fun w => T (f w) := by
  induction s generalizing f with
  | zero => rfl
  | succ s ih =>
    simp only [HumanTime.coin, ← ih, div_eq_inv_mul, ← h.add]
    rw [h.mul]

end Mean

/-- `T f` is the expectation of `f` under a law on states that fit `D`. -/
abbrev IsLaw (n : ℕ) (T : ((ι → List ℕ) → ℝ) → ℝ) (D : ι → List (Option ℕ)) : Prop :=
  Mean (fun S => Fits n S D) T

/-- Any way of mixing one pile: the mean of `f` over the orders that pile `l` may get. -/
structure Mixer where
  mean : List ℕ → (List ℕ → ℝ) → ℝ
  perm : ∀ l, Mean (fun l' => l'.Perm l) (mean l)

/-- The GSR riffle. -/
noncomputable def Mixer.riffle : Mixer where
  mean l f := HumanTime.coin l.length fun w => f (HumanTime.riffle w l)
  perm l := ⟨fun _ _ => coin_add _ _ _, fun _ _ => coin_mul _ _ _, coin_const _ _, fun _ _ h =>
    coin_mono fun _ hw => h _ (riffle_perm hw)⟩

omit [Fintype ι] in
/-- One action, when a pile is mixed by `X`. -/
def Action.by (X : Mixer) : Action ι → ((ι → List ℕ) → ℝ) → (ι → List ℕ) → ℝ
  | riffle i, f => fun S => X.mean (S i) fun l => f (update S i l)
  | cut i j k, f => fun S => f (doCut i j k S)
  | stack i j, f => fun S => f (doStack i j S)

omit [Fintype ι] in
lemma Action.by_riffle (a : Action ι) : a.by Mixer.riffle = a.expect := by cases a <;> rfl

/-- `T` is a law of the state after the script, however the piles were mixed at each step. -/
inductive Handled (n : ℕ) (r : ι) : Script ι → (((ι → List ℕ) → ℝ) → ℝ) → Prop
  | new : Handled n r [] fun f => f (newDeck n r)
  | step {as : Script ι} {T : ((ι → List ℕ) → ℝ) → ℝ} (h : Handled n r as T) (a : Action ι) (X : Mixer) :
      Handled n r (as ++ [a]) fun f => T (a.by X f)

omit [Fintype ι] in
lemma handled_expect (r : ι) (as : Script ι) : Handled n r as fun f => as.expect f (newDeck n r) := by
  induction as using List.reverseRecOn with
  | nil => exact .new
  | append_singleton as a ih =>
    simpa only [Script.expect_snoc, Action.by_riffle] using ih.step a Mixer.riffle

/-- Running one more legal action gives a law again. -/
lemma IsLaw.stepBy {T : ((ι → List ℕ) → ℝ) → ℝ} (h : IsLaw n T D) (X : Mixer) {cap : ℕ} {a : Action ι}
    (ha : a.Legal cap D) : IsLaw n (fun f => T (a.by X f)) (a.view D) := by
  cases a with
  | riffle i =>
    refine ⟨fun f g => ?_, fun c f => ?_, ?_, fun f g hfg => h.mono _ _ fun S hS =>
      (X.perm _).mono _ _ fun l hl => hfg _ (hS.perm hl)⟩
    · simp only [Action.by, (X.perm _).add, h.add]
    · simp only [Action.by, (X.perm _).mul, h.mul]
    · simpa only [Action.by, (X.perm _).one] using h.one
  | cut i j k =>
    exact ⟨fun f g => h.add _ _, fun c f => h.mul _ _, h.one, fun f g hfg =>
      h.mono _ _ fun S hS => hfg _ (hS.cut ha.1 ha.2.1 k)⟩
  | stack i j =>
    exact ⟨fun f g => h.add _ _, fun c f => h.mul _ _, h.one, fun f g hfg =>
      h.mono _ _ fun S hS => hfg _ (hS.stack ha.1)⟩

lemma IsLaw.step {T : ((ι → List ℕ) → ℝ) → ℝ} (h : IsLaw n T D) {cap : ℕ} {a : Action ι} (ha : a.Legal cap D) :
    IsLaw n (fun f => T (a.expect f)) (a.view D) := by
  simpa only [Action.by_riffle] using h.stepBy Mixer.riffle ha

/-! ### Neighbours under cuts and stacks -/

lemma adj_take {l : List ℕ} {k g : ℕ} (h : g + 1 < k) : Adj (l.take k) g ↔ Adj l g := by
  simp [Adj, h, (Nat.lt_succ_self g).trans h]

lemma adj_drop {l : List ℕ} {k g : ℕ} : Adj (l.drop k) g ↔ Adj l (k + g) := by
  simp [Adj, List.getElem?_drop, add_assoc]

lemma adj_append_left {l m : List ℕ} {g : ℕ} (h : g + 1 < l.length) :
    Adj (l ++ m) g ↔ Adj l g := by
  simp only [Adj, List.getElem?_append_left h,
    List.getElem?_append_left ((Nat.lt_succ_self g).trans h)]

lemma adj_append_right {l m : List ℕ} {g : ℕ} : Adj (l ++ m) (l.length + g) ↔ Adj m g := by
  simp [Adj, List.getElem?_append_right, add_assoc]

/-! ### Support: a riffle of `s` cards has at most `2 ^ s` outcomes -/

lemma indicator_bounds {β : Type*} (B : Set β) (x : β) :
    (0 : ℝ) ≤ B.indicator (fun _ => 1) x ∧ B.indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split <;> norm_num

lemma support_step {T : ((ι → List ℕ) → ℝ) → ℝ} (h : IsLaw n T D) {cap : ℕ} {a : Action ι}
    (ha : a.Legal cap D) {A : Set (ι → List ℕ)} (hA : A.Finite)
    (one : T (A.indicator fun _ => 1) = 1) :
    ∃ B : Set (ι → List ℕ), B.Finite ∧ B.ncard ≤ A.ncard * 2 ^ a.coinCount D ∧
      T (a.expect (B.indicator fun _ => 1)) = 1 := by
  have L := h.step ha
  have top : ∀ B : Set (ι → List ℕ), T (a.expect (B.indicator fun _ => 1)) ≤ 1 := fun B =>
    (L.mono _ (fun _ => 1) fun S _ => (indicator_bounds B S).2).trans L.one.le
  -- a deterministic action moves the support along
  have det : ∀ F : (ι → List ℕ) → (ι → List ℕ), (∀ f S, a.expect f S = f (F S)) →
      a.coinCount D = 0 → ∃ B : Set (ι → List ℕ), B.Finite ∧
        B.ncard ≤ A.ncard * 2 ^ a.coinCount D ∧ T (a.expect (B.indicator fun _ => 1)) = 1 := by
    intro F hF h0
    refine ⟨F '' A, hA.image F, by simpa [h0] using Set.ncard_image_le hA,
      le_antisymm (top _) (one.symm.le.trans (h.mono _ _ fun S _ => ?_))⟩
    rw [hF]
    by_cases hS : S ∈ A
    · rw [Set.indicator_of_mem hS, Set.indicator_of_mem (Set.mem_image_of_mem F hS)]
    · rw [Set.indicator_of_notMem hS]; exact (indicator_bounds _ _).1
  cases a with
  | cut i j k => exact det (doCut i j k) (fun _ _ => rfl) rfl
  | stack i j => exact det (doStack i j) (fun _ _ => rfl) rfl
  | riffle i =>
    set s := (D i).length
    let F : (ι → List ℕ) × List.Vector Bool s → (ι → List ℕ) :=
      fun p => update p.1 i (HumanTime.riffle p.2.toList (p.1 i))
    have hW : (A ×ˢ (Set.univ : Set (List.Vector Bool s))).Finite := hA.prod Set.finite_univ
    refine ⟨F '' (A ×ˢ Set.univ), hW.image F, ?_,
      le_antisymm (top _) (one.symm.le.trans (h.mono _ _ fun S hS => ?_))⟩
    · refine (Set.ncard_image_le hW).trans (le_of_eq ?_)
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]
      rfl
    · by_cases hSA : S ∈ A
      · rw [Set.indicator_of_mem hSA]
        refine (coin_const (S i).length 1).ge.trans (coin_mono fun w hw => le_of_eq ?_)
        have hB : update S i (HumanTime.riffle w (S i)) ∈ F '' (A ×ˢ Set.univ) :=
          ⟨(S, ⟨w, hw.trans (hS.length i)⟩), ⟨hSA, trivial⟩, rfl⟩
        rw [Set.indicator_of_mem hB]
      · rw [Set.indicator_of_notMem hSA]
        exact (coin_const (S i).length 0).ge.trans <| coin_mono fun w _ => (indicator_bounds _ _).1

/-! ### Unriffled cards and live piles -/

/-- Number of cards at known positions. -/
def known (l : List (Option ℕ)) : ℕ := l.countP Option.isSome

def needed (cap : ℕ) (D : ι → List (Option ℕ)) : ℕ := ∑ i, (known (D i) - 1) / cap

def alive (l : List (Option ℕ)) : ℕ := min 1 l.length

def live (D : ι → List (Option ℕ)) : ℕ := ∑ i, alive (D i)

lemma known_le (l : List (Option ℕ)) : known l ≤ l.length := List.countP_le_length

lemma chunk_cut {cap : ℕ} (hc : 0 < cap) (a b : ℕ) :
    (a + b - 1) / cap ≤ (a - 1) / cap + (b - 1) / cap + 1 := by
  have ha := Nat.lt_mul_div_succ (a - 1) hc
  have hb := Nat.lt_mul_div_succ (b - 1) hc
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hc]
  rw [mul_add] at ha hb
  have : ((a - 1) / cap + (b - 1) / cap + 1).succ * cap =
      cap * ((a - 1) / cap) + cap * 1 + (cap * ((b - 1) / cap) + cap * 1) := by
    simp only [Nat.succ_eq_add_one]; ring
  omega

lemma chunk_stack {cap : ℕ} (hc : 0 < cap) (a b : ℕ) :
    (a - 1) / cap + (b - 1) / cap ≤ (a + b - 1) / cap := by
  rw [Nat.le_div_iff_mul_le hc, add_mul]
  have := Nat.div_mul_le_self (a - 1) cap
  have := Nat.div_mul_le_self (b - 1) cap
  omega

lemma needed_step {cap : ℕ} (hc : 0 < cap) {a : Action ι} (ha : a.Legal cap D) :
    needed cap D ≤ needed cap (a.view D) + a.cutCount D := by
  cases a with
  | riffle i =>
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x = i
    · subst hx
      rw [Nat.div_eq_of_lt (by have := known_le (D x); have := ha.2; omega)]; exact Nat.zero_le _
    · simp [Action.view, hx]
  | cut i j k =>
    obtain ⟨hij, hj, -, -⟩ := ha
    have e := sum_two hij (F := fun x => (known (doCut i j k D x) - 1) / cap)
      (G := fun x => (known (D x) - 1) / cap) fun x hx hy => by simp only [doCut_other hx hy]
    have hs : known (D i) = known ((D i).take k) + known ((D i).drop k) := by
      rw [known, known, known, ← List.countP_append, List.take_append_drop]
    have := chunk_cut hc (known ((D i).take k)) (known ((D i).drop k))
    simp only [doCut_left, doCut_right hij, hj, hs] at e
    simp only [needed, Action.view, Action.cutCount]
    have : (known ([] : List (Option ℕ)) - 1) / cap = 0 := by simp [known]
    omega
  | stack i j =>
    have e := sum_two ha.1 (F := fun x => (known (doStack i j D x) - 1) / cap)
      (G := fun x => (known (D x) - 1) / cap) fun x hx hy => by simp only [doStack_other hx hy]
    have hs : known (D i ++ D j) = known (D i) + known (D j) := List.countP_append
    have := chunk_stack hc (known (D i)) (known (D j))
    simp only [doStack_left ha.1, doStack_right, hs] at e
    simp only [needed, Action.view, Action.cutCount]
    have : (known ([] : List (Option ℕ)) - 1) / cap = 0 := by simp [known]
    omega

lemma live_step {cap : ℕ} {a : Action ι} (ha : a.Legal cap D) :
    live (a.view D) + a.stackCount D = live D + a.cutCount D := by
  cases a with
  | riffle i =>
    simp only [Action.stackCount, Action.cutCount, add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x = i
    · subst hx; simp [Action.view, alive]
    · simp [Action.view, hx]
  | cut i j k =>
    obtain ⟨hij, hj, hk, hk'⟩ := ha
    have e := sum_two hij (F := fun x => alive (doCut i j k D x)) (G := fun x => alive (D x))
      fun x hx hy => by simp only [doCut_other hx hy]
    simp only [doCut_left, doCut_right hij, hj, alive, List.length_take, List.length_drop,
      List.length_nil] at e
    simp only [live, Action.view, Action.stackCount, Action.cutCount, alive]
    omega
  | stack i j =>
    obtain ⟨hij, hi, hj⟩ := ha
    have e := sum_two hij (F := fun x => alive (doStack i j D x)) (G := fun x => alive (D x))
      fun x hx hy => by simp only [doStack_other hx hy]
    have := List.length_pos_of_ne_nil hi
    have := List.length_pos_of_ne_nil hj
    simp only [doStack_left hij, doStack_right, alive, List.length_append, List.length_nil] at e
    simp only [live, Action.view, Action.stackCount, Action.cutCount, alive]
    omega

end Shufflemath.HumanTime
