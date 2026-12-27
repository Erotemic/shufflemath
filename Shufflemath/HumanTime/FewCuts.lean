module

public import Shufflemath.HumanTime.Sampling

@[expose] public section

/-!
# More than one hand needs three cuts

If the deck does not fit in one hand, a script with at most two cuts leaves some card that never
reaches some place, however often it riffles and whatever the piles.  `Stage` lists what is
known after `k` cuts: while the deck is one pile it cannot be riffled, and a stack only puts what two piles
can hold next to each other.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {D : ι → List (Option ℕ)}
  {T : ((ι → List ℕ) → ℝ) → ℝ}

open Classical in
/-- `E` has probability 0. -/
def Never (T : ((ι → List ℕ) → ℝ) → ℝ) (E : (ι → List ℕ) → Prop) : Prop :=
  T (fun S => if E S then 1 else 0) = 0

lemma Never.mono (h : IsLaw n T D) {E F : (ι → List ℕ) → Prop} (hF : Never T F)
    (e : ∀ S, Fits n S D → E S → F S) : Never T E := by
  classical
  refine le_antisymm ((h.mono _ _ fun S hS => ?_).trans_eq hF) ?_
  · by_cases c : E S
    · simp [c, e S hS c]
    · rw [ite_eq_right c]; split <;> norm_num
  · exact h.zero.symm.trans_le (h.mono _ _ fun S _ => by split <;> norm_num)

lemma Never.false (h : IsLaw n T D) {E : (ι → List ℕ) → Prop} (e : ∀ S, Fits n S D → ¬ E S) :
    Never T E := by
  classical
  exact (h.congr fun S hS => ite_eq_right (e S hS)).trans h.zero

lemma Never.exists_mem {α : Type*} (h : IsLaw n T D) {E : α → (ι → List ℕ) → Prop} {s : Finset α}
    (hE : ∀ g ∈ s, Never T (E g)) : Never T fun S => ∃ g ∈ s, E g S := by
  classical
  refine le_antisymm ?_ (h.zero.symm.trans_le (h.mono _ _ fun S _ => by split <;> norm_num))
  have : T (fun S => ∑ g ∈ s, if E g S then (1 : ℝ) else 0) = 0 := by
    rw [h.sum]; exact sum_eq_zero fun g hg => hE g hg
  refine (h.mono _ _ fun S _ => ?_).trans_eq this
  split
  · rename_i c
    obtain ⟨g, hg, hS⟩ := c
    refine le_trans (by simp [hS]) (single_le_sum (f := fun g => if E g S then (1 : ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hg)
  · exact sum_nonneg fun _ _ => by split <;> norm_num

lemma Never.exists_lt (h : IsLaw n T D) {E : ℕ → (ι → List ℕ) → Prop} {m : ℕ}
    (hE : ∀ g < m, Never T (E g)) : Never T fun S => ∃ g < m, E g S := by
  simpa using Never.exists_mem h (s := range m) (E := E) fun g hg => hE g (mem_range.mp hg)

lemma Never.compl (h : IsLaw n T D) {E : (ι → List ℕ) → Prop} (hE : Never T E) [DecidablePred E] :
    T (fun S => if ¬ E S then 1 else 0) = 1 := by
  have z : T (fun S => if E S then 1 else 0) = 0 := by
    classical
    exact (h.congr fun S _ => by congr).trans hE
  rw [← zero_add (T _)]
  nth_rw 1 [← z]
  rw [← h.add]
  exact (h.congr fun S _ => by by_cases c : E S <;> simp [c]).trans h.one

lemma Never.cut {i j : ι} {k : ℕ} (h : IsLaw n T D) {E F : (ι → List ℕ) → Prop} (hF : Never T F)
    (e : ∀ S, Fits n S D → E (doCut i j k S) → F S) :
    Never (fun f => T ((Action.cut i j k).expect f)) E := hF.mono h e

lemma Never.stack {i j : ι} (h : IsLaw n T D) {E F : (ι → List ℕ) → Prop} (hF : Never T F)
    (e : ∀ S, Fits n S D → E (doStack i j S) → F S) :
    Never (fun f => T ((Action.stack i j).expect f)) E := hF.mono h e

lemma Never.riffle {i : ι} (h : IsLaw n T D) (X : Mixer) {x : ι} {c : ℕ} (hF : Never T fun S => c ∈ S x) :
    Never (fun f => T ((Action.riffle i).by X f)) fun S => c ∈ S x := by
  classical
  refine (h.congr fun S _ => ?_).trans hF
  simp only [Action.by]
  refine ((X.perm (S i)).congr fun l hl => ?_).trans ((X.perm (S i)).const _)
  by_cases hx : x = i
  · subst hx; simp only [update_self, hl.mem_iff]; congr
  · simp only [update_of_ne hx]; congr

/-- The deck is one pile, in slot `r`. -/
def Whole (n : ℕ) (D : ι → List (Option ℕ)) (r : ι) : Prop := (D r).length = n ∧ ∀ i ≠ r, D i = []

/-- What is known after `k` cuts, up to two. -/
inductive Stage (n : ℕ) (T : ((ι → List ℕ) → ℝ) → ℝ) (D : ι → List (Option ℕ)) : ℕ → Prop
  /-- A new deck. -/
  | zero (r : ι) : D = newView n r → Stage n T D 0
  /-- As many piles as cuts allow: each lacks a card. -/
  | apart (k : ℕ) : 1 ≤ k → live D = k + 1 → (∀ i, D i ≠ [] → ∃ c < n, Never T fun S => c ∈ S i) →
      Stage n T D k
  /-- Two piles were stacked: the upper places lack a card, and the lower ones. -/
  | joined (r : ι) (a c c' : ℕ) : Whole n D r → 0 < a → a < n → c < n → c' < n →
      (∀ g < a, Never T fun S => (S r)[g]? = some c) →
      (∀ g ≥ a, Never T fun S => (S r)[g]? = some c') → Stage n T D 1
  /-- Two piles after two cuts: one lacks a card. -/
  | pair (i : ι) (c : ℕ) : live D = 2 → D i ≠ [] → c < n → (Never T fun S => c ∈ S i) → Stage n T D 2
  /-- One pile after two cuts: some place lacks a card. -/
  | last (r : ι) (g c : ℕ) : Whole n D r → g < n → c < n →
      (Never T fun S => (S r)[g]? = some c) → Stage n T D 2

lemma alive_eq {l : List (Option ℕ)} : alive l = if l = [] then 0 else 1 := by
  cases l <;> simp [alive]

/-- `live` counts the nonempty piles. -/
lemma live_eq (D : ι → List (Option ℕ)) : live D = #{i | D i ≠ []} := by
  simp [live, alive_eq, card_filter]

lemma whole_of_live {S : ι → List ℕ} (hS : Fits n S D) (h : live D = 1) : ∃ r, Whole n D r := by
  rw [live_eq, card_eq_one] at h
  obtain ⟨r, hr⟩ := h
  have others : ∀ i ≠ r, D i = [] := fun i hi => by
    by_contra c
    have : i ∈ ({i | D i ≠ []} : Finset ι) := by simpa using c
    rw [hr] at this
    exact hi (by simpa using this)
  refine ⟨r, ?_, others⟩
  have := congrArg Multiset.card hS.cards
  rw [Multiset.card_sum, sum_eq_single r (fun i _ hi => by
    have := hS.length i; rw [others i hi] at this; simpa using this) (by simp)] at this
  rw [← hS.length r]; simpa using this

lemma IsLaw.exists (h : IsLaw n T D) : ∃ S, Fits n S D := by
  by_contra c
  push Not at c
  have := h.mono (fun _ => 1) (fun _ => 0) fun S hS => (c S hS).elim
  rw [h.one, h.zero] at this
  norm_num at this

lemma whole_newView (n : ℕ) (r : ι) : Whole n (newView n r) r :=
  ⟨by simp [onePile_same], fun _ hi => onePile_other hi _⟩

lemma Whole.eq {r x : ι} (h : Whole n D r) (hx : D x ≠ []) : x = r := by
  by_contra c; exact hx (h.2 x c)

lemma Whole.no_riffle {r i : ι} (h : Whole n D r) (hcap : cap < n)
    (ha : (Action.riffle i).Legal cap D) : False := by
  have hi : D i ≠ [] := List.ne_nil_of_length_pos (by have := ha.1; omega)
  obtain rfl := h.eq hi
  have := ha.2; have := h.1; omega

lemma Whole.no_stack {r i j : ι} (h : Whole n D r) (ha : (Action.stack i j).Legal cap D) : False :=
  ha.1 ((h.eq ha.2.1).trans (h.eq ha.2.2).symm)

lemma fits_newView {S : ι → List ℕ} {r : ι} (hS : Fits n S (newView n r)) : S r = List.range n := by
  have hl : (S r).length = n := by simpa [onePile_same] using hS.length r
  refine List.ext_getElem (by simpa using hl) fun g hg _ => ?_
  have := (hS.known r).get hg (by simpa [onePile_same] using hl ▸ hg) g (by simp [onePile_same])
  simpa using this

lemma live_newView (hn : 0 < n) (r : ι) : live (newView n r) = 1 := by
  rw [live, sum_onePile r _ alive (by simp [alive])]
  simp [alive]; omega

/-- One more action, as long as there are at most two cuts. -/
lemma Stage.step {k : ℕ} (hcap : cap < n) (h : IsLaw n T D) (st : Stage n T D k) {a : Action ι}
    (ha : a.Legal cap D) (hk : k + a.cutCount D ≤ 2) (X : Mixer) :
    Stage n (fun f => T (a.by X f)) (a.view D) (k + a.cutCount D) := by
  have hn : 0 < n := by omega
  have h' := h.stepBy X ha
  have hl := live_step ha
  cases a with
  | riffle i =>
    simp only [Action.stackCount, Action.cutCount, add_zero] at hl ⊢
    have ne : ∀ x, (Action.riffle i).view D x ≠ [] → D x ≠ [] := fun x hx e => hx <| by
      by_cases c : x = i
      · subst c; simp [Action.view, e]
      · simp [Action.view, c, e]
    have ne' : ∀ x, D x ≠ [] → (Action.riffle i).view D x ≠ [] := fun x hx => by
      by_cases c : x = i
      · subst c; simpa [Action.view] using hx
      · simpa [Action.view, c] using hx
    cases st with
    | zero r e => subst e; exact ((whole_newView n r).no_riffle hcap ha).elim
    | apart _ h1 hL hm =>
      refine .apart k h1 (hl.trans hL) fun x hx => ?_
      obtain ⟨c, hc, hN⟩ := hm x (ne x hx)
      exact ⟨c, hc, hN.riffle h X⟩
    | joined r _ _ _ hw => exact (hw.no_riffle hcap ha).elim
    | pair x c hL hx hc hN => exact .pair x c (hl.trans hL) (ne' x hx) hc (hN.riffle h X)
    | last r _ _ hw => exact (hw.no_riffle hcap ha).elim
  | cut i j m =>
    obtain ⟨hij, hj, hm0, hm⟩ := ha
    simp only [Action.stackCount, Action.cutCount, add_zero] at hl hk ⊢
    have hi : D i ≠ [] := List.ne_nil_of_length_pos (by omega)
    cases st with
    | zero r e =>
      subst e
      obtain rfl := (whole_newView n r).eq hi
      rw [live_newView hn] at hl
      refine .apart 1 le_rfl hl fun x hx => ?_
      by_cases hxi : x = i
      · subst hxi
        refine ⟨m, by simpa [onePile_same] using hm, Never.false h fun S hS => ?_⟩
        simp [fits_newView hS, List.take_range]
      by_cases hxj : x = j
      · subst hxj
        refine ⟨0, hn, Never.false h fun S hS => ?_⟩
        show 0 ∉ doCut i x m S x
        rw [doCut_right hij, fits_newView hS, List.mem_drop_iff_getElem]
        simp; omega
      · exact absurd ((doCut_other hxi hxj).trans (onePile_other hxi _)) hx
    | apart _ h1 hL hA =>
      refine .apart (k + 1) (by omega) (by omega) fun x hx => ?_
      by_cases hxi : x = i
      · subst hxi
        obtain ⟨c, hc, hN⟩ := hA x hi
        exact ⟨c, hc, hN.cut h fun S _ hS => List.mem_of_mem_take (doCut_left (S := S) ▸ hS)⟩
      by_cases hxj : x = j
      · subst hxj
        obtain ⟨c, hc, hN⟩ := hA i hi
        exact ⟨c, hc, hN.cut h fun S _ hS => List.mem_of_mem_drop (doCut_right (S := S) hij ▸ hS)⟩
      · obtain ⟨c, hc, hN⟩ := hA x (by rwa [Action.view, doCut_other hxi hxj] at hx)
        exact ⟨c, hc, hN.cut h fun S _ hS => doCut_other (S := S) hxi hxj ▸ hS⟩
    | joined r b c c' hw hb hbn hc hc' hN hN' =>
      obtain rfl := hw.eq hi
      have hL : live D = 1 := by
        rw [live, sum_eq_single i (fun x _ hx => by simp [hw.2 x hx, alive]) (by simp), alive, hw.1]
        omega
      rcases le_total m b with hmb | hmb
      · refine .pair i c (by omega) (List.ne_nil_of_length_pos ?_) hc ?_
        · simp [Action.view]; omega
        · refine (Never.exists_lt h hN).cut h fun S _ hS => ?_
          rw [doCut_left, List.mem_take_iff_getElem] at hS
          obtain ⟨g, hg, e⟩ := hS
          exact ⟨g, by omega, by rw [List.getElem?_eq_getElem (by omega), e]⟩
      · refine .pair j c' (by omega) (List.ne_nil_of_length_pos ?_) hc' ?_
        · simp [Action.view, doCut_right hij]; omega
        · refine (Never.exists_lt (m := n) h (E := fun g S => b ≤ g ∧ (S i)[g]? = some c')
            fun g _ => ?_).cut h fun S hF hS => ?_
          · by_cases hg : b ≤ g
            · exact (hN' g hg).mono h fun S _ hS => hS.2
            · exact Never.false h fun S _ hS => hg hS.1
          · rw [doCut_right hij, List.mem_drop_iff_getElem] at hS
            obtain ⟨g, hg, e⟩ := hS
            have := hF.length i
            have := hw.1
            exact ⟨m + g, by omega, by omega, by rw [List.getElem?_eq_getElem (by omega), e]⟩
    | pair => omega
    | last => omega
  | stack i j =>
    have hij := ha.1
    simp only [Action.stackCount, Action.cutCount, add_zero] at hl hk ⊢
    have li := List.length_pos_of_ne_nil ha.2.1
    have lj := List.length_pos_of_ne_nil ha.2.2
    -- once one pile is left it is pile `i`
    have one : live D = 2 → Whole n (doStack i j D) i ∧ (D i).length < n := fun hL => by
      obtain ⟨S, hS⟩ := h'.exists
      obtain ⟨r, hr⟩ := whole_of_live hS (by omega)
      have hri : i = r := hr.eq (by simp [Action.view, doStack_left hij, ha.2.1])
      subst hri
      have := hr.1
      simp only [Action.view, doStack_left hij, List.length_append] at this
      exact ⟨hr, by omega⟩
    have third : ∀ x, D x ≠ [] → x ≠ i → x ≠ j → 3 ≤ live D := fun x hx hxi hxj => by
      rw [live_eq, ← card_eq_three.mpr ⟨x, i, j, hxi, hxj, hij, rfl⟩]
      refine card_le_card fun y hy => ?_
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [hx, ha.2.1, ha.2.2]
    cases st with
    | zero r e => subst e; exact ((whole_newView n r).no_stack ha).elim
    | joined r _ _ _ hw => exact (hw.no_stack ha).elim
    | last r _ _ hw => exact (hw.no_stack ha).elim
    | apart _ h1 hL hA =>
      obtain ⟨c, hc, hN⟩ := hA i ha.2.1
      obtain ⟨c', hc', hN'⟩ := hA j ha.2.2
      obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
      · obtain ⟨hw, hlt⟩ := one hL
        refine .joined i (D i).length c c' hw li hlt hc hc' (fun g hg => ?_) fun g hg => ?_
        · refine hN.stack h fun S hS e => ?_
          rw [doStack_left hij, List.getElem?_append_left (by rw [hS.length]; exact hg)] at e
          exact List.mem_of_getElem? e
        · refine hN'.stack h fun S hS e => ?_
          rw [doStack_left hij, List.getElem?_append_right (by rw [hS.length]; exact hg)] at e
          exact List.mem_of_getElem? e
      · obtain ⟨x, hx, hxi, hxj⟩ : ∃ x, D x ≠ [] ∧ x ≠ i ∧ x ≠ j := by
          by_contra c
          push Not at c
          have : live D ≤ #({i, j} : Finset ι) := by
            rw [live_eq]
            refine card_le_card fun y hy => ?_
            simp only [mem_filter, mem_univ, true_and] at hy
            by_cases hyi : y = i
            · simp [hyi]
            · simp [c y hy hyi]
          have := card_le_two (a := i) (b := j)
          omega
        obtain ⟨d, hd, hNd⟩ := hA x hx
        refine .pair x d (by omega) (by rwa [Action.view, doStack_other hxi hxj]) hd ?_
        exact hNd.stack h fun S _ hS => doStack_other (S := S) hxi hxj ▸ hS
    | pair x c hL hx hc hN =>
      obtain ⟨hw, hlt⟩ := one hL
      by_cases hxi : x = i
      · subst hxi
        refine .last x 0 c hw hn hc (hN.stack h fun S hS e => ?_)
        rw [doStack_left hij, List.getElem?_append_left (by rw [hS.length]; exact li)] at e
        exact List.mem_of_getElem? e
      by_cases hxj : x = j
      · subst hxj
        refine .last i (D i).length c hw hlt hc (hN.stack h fun S hS e => ?_)
        rw [doStack_left hij, List.getElem?_append_right (by rw [hS.length])] at e
        exact List.mem_of_getElem? e
      · have := third x hx hxi hxj; omega

lemma stage {as : Script ι} {r : ι} (H : Handled n r as T) (hcap : cap < n) (h : as.Legal cap (newView n r))
    (hk : as.total Action.cutCount (newView n r) ≤ 2) :
    Stage n T (as.view (newView n r))
      (as.total Action.cutCount (newView n r)) := by
  induction H with
  | new => exact .zero r rfl
  | step H a X ih =>
    rw [Script.legal_snoc] at h
    rw [Script.total_snoc] at hk ⊢
    rw [Script.view_snoc]
    exact (ih h.1 (by omega)).step hcap (H.isLaw h.1) h.2 hk X

/-- A count restriction on any named cards and places rules out at least the
uniform mass of the excluded counts. The law can use any in-hand mixers. -/
theorem Script.Plays.tv_ge_of_draw_count {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Handled n r as T) (A B : Finset (Fin n)) (P : ℕ → Prop) [DecidablePred P]
    (rare : Never T fun S => ¬ P (drawCount A B (S r'))) :
    1 - drawWays n #A #B P / (n.choose #B : ℝ) ≤ lawTV n T r' := by
  classical
  have L := H.isLaw h.legal
  have sure : T (fun S => if P (drawCount A B (S r')) then 1 else 0) = 1 := by
    simpa using Never.compl L rare
  have le := L.le_avg h.ends (m := 1) (f := fun l => if P (drawCount A B l) then 1 else 0)
    (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
  have ref := avg_draw_event A B P
  rw [avg, Fintype.card_perm, Fintype.card_fin] at ref
  rw [sure, ref, one_mul] at le
  exact sub_le_iff_le_add'.mpr le

/-- If at least `k` cards must travel from `A` to `B`, upper bounds on the
two set sizes suffice. Enlarge the sets before applying the count test. -/
theorem Script.Plays.tv_ge_of_quota {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Handled n r as T) {A B : Finset (Fin n)} {a b k : ℕ}
    (ha : #A ≤ a) (hb : #B ≤ b) (an : a ≤ n) (bn : b ≤ n)
    (forced : Never T fun S => drawCount A B (S r') < k) :
    1 - drawWays n a b (k ≤ ·) / (n.choose b : ℝ) ≤ lawTV n T r' := by
  obtain ⟨A', subA, _, sizeA⟩ := exists_subsuperset_card_eq (subset_univ A) ha (by simpa using an)
  obtain ⟨B', subB, _, sizeB⟩ := exists_subsuperset_card_eq (subset_univ B) hb (by simpa using bn)
  rw [← sizeA, ← sizeB]
  exact h.tv_ge_of_draw_count H A' B' (k ≤ ·)
    (forced.mono (H.isLaw h.legal) fun S _ bad =>
      lt_of_le_of_lt (drawCount_mono subA subB (S r')) (not_le.mp bad))

/-- If cards in `A` can never enter positions in `B`, test that event under a uniform deck.
The sets may have different sizes, and the within-pile mixers may have any law. -/
theorem Script.Plays.tv_ge_of_missing {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Handled n r as T) (A B : Finset (Fin n))
    (miss : ∀ i ∈ B, ∀ c ∈ A, Never T fun S => (S r')[i.val]? = some c.val) :
    1 - (n - #A).choose #B / (n.choose #B : ℝ) ≤ lawTV n T r' := by
  classical
  have L := H.isLaw h.legal
  let hit (l : List ℕ) := ∃ i ∈ B, ∃ c ∈ A, l[i.val]? = some c.val
  have never : Never T fun S => hit (S r') :=
    Never.exists_mem L fun i hi => Never.exists_mem L (miss i hi)
  have none : Never T fun S => ¬ drawCount A B (S r') = 0 := by
    simpa [drawCount, card_eq_zero, filter_eq_empty_iff, hit] using never
  have bound := h.tv_ge_of_draw_count H A B (· = 0) none
  simpa [drawWays] using bound

/-- A card that never reaches some place costs `1/n`. -/
lemma Script.Plays.tv_ge_of_never {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Handled n r as T) {g c : ℕ} (hg : g < n) (hc : c < n) (hN : Never T fun S => (S r')[g]? = some c) :
    1 / n ≤ lawTV n T r' := by
  have pos : 0 < n := by omega
  have h1 := h.tv_ge_of_missing H {⟨c, hc⟩} {⟨g, hg⟩} (by simpa using hN)
  simp only [card_singleton, Nat.choose_one_right, Nat.cast_sub pos, Nat.cast_one] at h1
  have : (0 : ℝ) < n := by positivity
  rwa [show (1 : ℝ) - (n - 1) / n = 1 / n by field_simp; ring] at h1

/-- **More than one hand needs three cuts**, whatever is done to the piles in hand. -/
theorem Script.Plays.three_cuts_by {as : Script ι} {r r' : ι} (h : as.Plays cap n r r')
    (H : Handled n r as T) (hcap : cap < n) (hn : 2 ≤ n) {ε : ℝ} (hε : lawTV n T r' ≤ ε) (small : ε < 1 / n) :
    3 ≤ as.total Action.cutCount (newView n r) := by
  by_contra hk
  have L := H.isLaw h.legal
  have hw : Whole n (as.view (newView n r)) r' := ⟨h.length, h.ends⟩
  have hL : live (as.view (newView n r)) = 1 := by
    rw [live, sum_eq_single r' (fun x _ hx => by simp [h.ends x hx, alive]) (by simp), alive, h.length]
    omega
  have main : ∀ g < n, ∀ c < n,
      ¬ Never T fun S => (S r')[g]? = some c := fun g hg c hc hN =>
    absurd (h.tv_ge_of_never H hg hc hN) (by linarith)
  have st := stage H hcap h.legal (by omega)
  generalize as.total Action.cutCount (newView n r) = k at st hk
  cases st with
  | zero x e =>
    have hx : r' = x := (e ▸ whole_newView n x : Whole n _ x).eq
      (List.ne_nil_of_length_pos (by rw [h.length]; omega))
    subst hx
    refine main 0 (by omega) 1 (by omega) (Never.false L fun S hS => ?_)
    rw [e] at hS
    simp [fits_newView hS, List.getElem?_range (show 0 < n by omega)]
  | apart _ h1 hA => omega
  | joined x a c c' hx ha han hc hc' hN =>
    obtain rfl := hx.eq (List.ne_nil_of_length_pos (by rw [h.length]; omega) : _ ≠ [])
    exact main 0 (by omega) c hc (hN 0 ha)
  | pair x c hp => omega
  | last x g c hx hg hc hN =>
    obtain rfl := hx.eq (List.ne_nil_of_length_pos (by rw [h.length]; omega) : _ ≠ [])
    exact main g hg c hc hN

theorem Script.Plays.three_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (hcap : cap < n)
    (hn : 2 ≤ n) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (small : ε < 1 / n) :
    3 ≤ as.total Action.cutCount (newView n r) := h.three_cuts_by (handled_expect r as) hcap hn hε small

end Shufflemath.HumanTime
