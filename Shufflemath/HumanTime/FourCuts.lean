module

public import Shufflemath.HumanTime.FewCuts
public import Shufflemath.HumanTime.Colours

@[expose] public section

/-!
# Two full hands need four cuts

If `n ≥ 2 cap - 1`, a script with three cuts is at least `1 / n` from uniform, however its piles are mixed
(`Script.Plays.four_cuts_by`).  Colour the cards with two colours.  Then for some colouring one of these stays true to the end:

* a pile holds a fixed number of cards of each colour, or
* some place never gets a card of one colour, or
* a stretch of about half the deck has at most one card of a colour that about half the cards have.

What can break the first is a cut through a pile that was riffled after a stack.  Such a pile fits in one hand, so the rest
is a pile `y` of at least `n - cap` cards, and that one has a single colour.  `Stage₄` lists the cases.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ} {D : ι → List (Option ℕ)}
  {T : ((ι → List ℕ) → ℝ) → ℝ}

/-! ### Things that are sure -/

/-- `P` holds for sure. -/
def Sure (T : ((ι → List ℕ) → ℝ) → ℝ) (P : (ι → List ℕ) → Prop) : Prop := Never T fun S => ¬P S

/-- What an action may do to a state. -/
def Action.Moved : Action ι → (ι → List ℕ) → (ι → List ℕ) → Prop
  | riffle i, S, S' => ∃ l, l.Perm (S i) ∧ S' = update S i l
  | cut i j k, S, S' => S' = doCut i j k S
  | stack i j, S, S' => S' = doStack i j S

lemma Sure.of (h : IsLaw n T D) {P : (ι → List ℕ) → Prop} (e : ∀ S, Fits n S D → P S) : Sure T P :=
  Never.false h fun S hS => not_not.mpr (e S hS)

lemma Sure.by {P Q : (ι → List ℕ) → Prop} (hP : Sure T P) (h : IsLaw n T D) {a : Action ι} (X : Mixer)
    (e : ∀ S S', Fits n S D → P S → a.Moved S S' → Q S') : Sure (fun f => T (a.by X f)) Q := by
  classical
  refine le_antisymm ((h.mono _ _ fun S hS => ?_).trans_eq hP) (h.zero.symm.trans_le (h.mono _ _ fun S _ => ?_))
  · by_cases c : P S
    · rw [ite_eq_right (not_not.mpr c)]
      cases a with
      | riffle i =>
        refine ((X.perm (S i)).mono _ (fun _ => 0) fun l hl => ?_).trans_eq (X.perm (S i)).zero
        beta_reduce; rw [ite_eq_right (not_not.mpr (e S _ hS c ⟨l, hl, rfl⟩))]
      | cut i j k => simp only [Action.by]; rw [ite_eq_right (not_not.mpr (e S _ hS c rfl))]
      | stack i j => simp only [Action.by]; rw [ite_eq_right (not_not.mpr (e S _ hS c rfl))]
    · rw [ite_eq_left c]
      cases a with
      | riffle i =>
        exact ((X.perm (S i)).mono _ (fun _ => 1) fun l _ => by beta_reduce; split <;> norm_num).trans_eq (X.perm (S i)).one
      | cut i j k => simp only [Action.by]; split <;> norm_num
      | stack i j => simp only [Action.by]; split <;> norm_num
  · cases a with
    | riffle i =>
      exact (X.perm (S i)).zero.symm.trans_le ((X.perm (S i)).mono (fun _ => 0) _ fun l _ => by beta_reduce; split <;> norm_num)
    | cut i j k => simp only [Action.by]; split <;> norm_num
    | stack i j => simp only [Action.by]; split <;> norm_num

lemma Sure.exists {P : (ι → List ℕ) → Prop} (hP : Sure T P) (h : IsLaw n T D) : ∃ S, Fits n S D ∧ P S := by
  classical
  by_contra c
  push Not at c
  refine zero_ne_one (hP.symm.trans ((h.congr fun S hS => ?_).trans h.one))
  beta_reduce; exact ite_eq_left (c S hS)

lemma Sure.and {P Q : (ι → List ℕ) → Prop} (hP : Sure T P) (hQ : Sure T Q) (h : IsLaw n T D) :
    Sure T fun S => P S ∧ Q S := by
  classical
  refine le_antisymm ?_ (h.zero.symm.trans_le (h.mono _ _ fun S _ => by split <;> norm_num))
  have e := h.add (fun S => if ¬P S then (1 : ℝ) else 0) fun S => if ¬Q S then 1 else 0
  have z : T (fun S => (if ¬P S then (1 : ℝ) else 0) + if ¬Q S then 1 else 0) = 0 := by
    have p : T (fun S => if ¬P S then (1 : ℝ) else 0) = 0 := (h.congr fun S _ => by beta_reduce; congr).trans hP
    have q : T (fun S => if ¬Q S then (1 : ℝ) else 0) = 0 := (h.congr fun S _ => by beta_reduce; congr).trans hQ
    rw [e, p, q, add_zero]
  refine (h.mono _ _ fun S _ => ?_).trans_eq z
  by_cases p : P S <;> by_cases q : Q S <;> simp [p, q]

/-! ### Piles that are not empty -/

lemma ne_of_card {t : Finset ι} (lt : live D < #t) (h : ∀ x ∈ t, D x ≠ []) : False := by
  rw [live_eq] at lt
  exact absurd (card_le_card fun x hx => by simpa using h x hx) (not_le.mpr lt)

/-- With two piles, a third is empty. -/
lemma of_two (hL : live D = 2) {x y z : ι} (hx : D x ≠ []) (hy : D y ≠ []) (hz : D z ≠ []) (xy : x ≠ y) : z = x ∨ z = y := by
  by_contra c
  push Not at c
  refine ne_of_card (D := D) (t := {x, y, z}) ?_ (by simp [hx, hy, hz])
  rw [hL, card_eq_three.mpr ⟨x, y, z, xy, c.1.symm, c.2.symm, rfl⟩]; norm_num

lemma of_three (hL : live D = 3) {x y z w : ι} (hx : D x ≠ []) (hy : D y ≠ []) (hz : D z ≠ []) (hw : D w ≠ []) (xy : x ≠ y)
    (xz : x ≠ z) (yz : y ≠ z) : w = x ∨ w = y ∨ w = z := by
  by_contra c
  push Not at c
  refine ne_of_card (D := D) (t := {w, x, y, z}) ?_ (by simp [hx, hy, hz, hw])
  rw [hL, card_insert_of_notMem (by simp [c.1, c.2.1, c.2.2]), card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩]; norm_num

lemma exists_third (hL : live D = 3) (x y : ι) : ∃ z, D z ≠ [] ∧ z ≠ x ∧ z ≠ y := by
  by_contra c
  push Not at c
  have : live D ≤ #({x, y} : Finset ι) := by
    rw [live_eq]
    refine card_le_card fun z hz => ?_
    simp only [mem_filter, mem_univ, true_and] at hz
    by_cases hx : z = x
    · simp [hx]
    · simp [c z hz hx]
  have := card_le_two (a := x) (b := y)
  omega

lemma Fits.sum_len {S : ι → List ℕ} (h : Fits n S D) : ∑ x, (D x).length = n := by
  have := congrArg Multiset.card h.cards
  rw [Multiset.card_sum, Multiset.card_range] at this
  rw [← this]
  exact sum_congr rfl fun x _ => by rw [← h.length x]; rfl

lemma len_two {S : ι → List ℕ} (h : Fits n S D) (hL : live D = 2) {x y : ι} (hx : D x ≠ []) (hy : D y ≠ []) (xy : x ≠ y) :
    (D x).length + (D y).length = n := by
  rw [← h.sum_len]
  refine (sum_eq_add (s := univ) (f := fun z => (D z).length) x y xy (fun z _ hz => ?_) (fun h => (h (mem_univ _)).elim) fun h => (h (mem_univ _)).elim).symm
  by_contra c
  have := of_two hL hx hy (z := z) (fun e => c (by simp [e])) xy
  tauto

lemma Fits.lt_of_mem {S : ι → List ℕ} (h : Fits n S D) {x : ι} {c : ℕ} (hc : c ∈ S x) : c < n := by
  have : c ∈ ∑ i, (S i : Multiset ℕ) := Multiset.mem_sum.mpr ⟨x, mem_univ x, hc⟩
  rwa [h.cards, Multiset.mem_range] at this

lemma Fits.disjoint {S : ι → List ℕ} (h : Fits n S D) {x y : ι} (xy : x ≠ y) {c : ℕ} (hx : c ∈ S x) (hy : c ∈ S y) : False := by
  have one : Multiset.count c (∑ i, (S i : Multiset ℕ)) ≤ 1 := by
    rw [h.cards]; exact Multiset.nodup_iff_count_le_one.mp (Multiset.nodup_range n) c
  rw [Multiset.count_sum'] at one
  have := sum_le_sum_of_subset (f := fun i => Multiset.count c (S i : Multiset ℕ)) (subset_univ {x, y})
  rw [sum_pair xy] at this
  have a := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_coe.mpr hx)
  have b := Multiset.one_le_count_iff_mem.mpr (Multiset.mem_coe.mpr hy)
  omega

lemma Fits.nodup {S : ι → List ℕ} (h : Fits n S D) (x : ι) : (S x).Nodup := by
  rw [← Multiset.coe_nodup]
  refine Multiset.nodup_of_le (single_le_sum (f := fun i => (S i : Multiset ℕ)) (fun _ _ => Multiset.zero_le _) (mem_univ x)) ?_
  rw [h.cards]; exact Multiset.nodup_range n

lemma Fits.ne_nil {S : ι → List ℕ} (h : Fits n S D) {x : ι} (hx : D x ≠ []) : S x ≠ [] := by
  rw [← List.length_pos_iff, h.length, List.length_pos_iff]; exact hx

/-! ### Uniform decks do none of this -/

/-- Cards of one colour. -/
def hue (n : ℕ) (b : ℕ → Bool) (v : Bool) : ℕ := #((range n).filter fun c => b c = v)

/-- Both colours occur. -/
def Both (n : ℕ) (b : ℕ → Bool) : Prop := ∀ v, ∃ c < n, b c = v

lemma Both.hue_pos {b : ℕ → Bool} (h : Both n b) (v : Bool) : 0 < hue n b v := by
  obtain ⟨c, hc, e⟩ := h v; exact card_pos.mpr ⟨c, by simp [hc, e]⟩

lemma hue_add_hue (n : ℕ) (b : ℕ → Bool) (v : Bool) : hue n b v + hue n b (!v) = n := by
  have := card_filter_add_card_filter_not (s := range n) fun c => b c = v
  rw [card_range] at this
  rw [hue, hue]
  refine Eq.trans (congrArg _ (congrArg card (filter_congr fun c _ => ?_))) this
  cases b c <;> cases v <;> simp

lemma hue_eq_room (b : ℕ → Bool) (v : Bool) : hue n b v = room (fun c : Fin n => b c) v := by
  rw [hue, room]
  refine (card_bij (fun (c : Fin n) _ => (c : ℕ)) (fun c hc => ?_) (fun _ _ _ _ e => Fin.ext e) fun c hc => ?_).symm
  · simpa using hc
  · obtain ⟨h, e⟩ := mem_filter.mp hc
    exact ⟨⟨c, mem_range.mp h⟩, by simpa using e, rfl⟩

open Classical in
/-- An event that a proportion `1 / n` of all decks avoids costs `1 / n`. -/
lemma tv_ge_of_sure (h : IsLaw n T D) {r : ι} (hw : Whole n D r) {P : List ℕ → Prop} (hP : Sure T fun S => P (S r))
    (hn : 0 < n) [DecidablePred fun σ : Equiv.Perm (Fin n) => ¬P (deck σ)]
    (many : (n - 1).factorial ≤ #{σ : Equiv.Perm (Fin n) | ¬P (deck σ)}) : (1 : ℝ) / n ≤ lawTV n T r := by
  classical
  have sure : T (fun S => if P (S r) then 1 else 0) = 1 := by
    have e := h.add (fun S => if P (S r) then (1 : ℝ) else 0) fun S => if ¬P (S r) then 1 else 0
    have one : T (fun S => (if P (S r) then (1 : ℝ) else 0) + if ¬P (S r) then 1 else 0) = 1 :=
      (h.congr fun S _ => by by_cases x : P (S r) <;> simp [x]).trans h.one
    have zero : T (fun S => if ¬P (S r) then (1 : ℝ) else 0) = 0 := by
      refine Eq.trans (h.congr fun S _ => ?_) hP; congr
    rw [one, zero, add_zero] at e; exact e.symm
  have le := h.event_le hw.2 P
  rw [sure] at le
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Equiv.Perm (Fin n)))) fun σ => P (deck σ)
  rw [card_univ, Fintype.card_perm, Fintype.card_fin] at split
  have split : (#{σ : Equiv.Perm (Fin n) | P (deck σ)} : ℝ) + #{σ : Equiv.Perm (Fin n) | ¬P (deck σ)} = n.factorial := by
    exact_mod_cast split
  have many : ((n - 1).factorial : ℝ) ≤ #{σ : Equiv.Perm (Fin n) | ¬P (deck σ)} := by
    exact Nat.cast_le.mpr (many.trans (le_of_eq (by congr!)))
  have f : (n.factorial : ℝ) = n * (n - 1).factorial := by exact_mod_cast (Nat.mul_factorial_pred hn.ne').symm
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have f0 : (0 : ℝ) < (n - 1).factorial := by positivity
  have : (#{σ : Equiv.Perm (Fin n) | P (deck σ)} : ℝ) / n.factorial ≤ 1 - 1 / n := by
    rw [div_le_iff₀ (by positivity), f]; field_simp; rw [f] at split; nlinarith
  linarith

/-- Decks with given colours at two places. -/
lemma card_colours_two (b : ℕ → Bool) {x y : Fin n} (xy : x ≠ y) (v w : Bool) :
    #{σ : Equiv.Perm (Fin n) | b (σ x) = v ∧ b (σ y) = w} = (n - 2).factorial * (hue n b v * (hue n b w - if v = w then 1 else 0)) := by
  classical
  have e : #{σ : Equiv.Perm (Fin n) | b (σ x) = v ∧ b (σ y) = w} =
      wears (fun c : Fin n => b c) {x, y} fun c => if c = x then v else w := by
    refine congrArg card (filter_congr fun σ _ => ?_)
    simp [Wears, xy.symm]
  rw [e, count_colours, card_pair xy]
  have wa : ∀ a, want {x, y} (fun c => if c = x then v else w) a = (if v = a then 1 else 0) + if w = a then 1 else 0 := by
    intro a
    rw [want, filter_insert, filter_singleton]
    simp only [ite_true, xy.symm, ite_false]
    by_cases h1 : v = a <;> by_cases h2 : w = a <;> simp [h1, h2, xy]
  congr 1
  rw [Fintype.prod_bool, wa, wa, ← hue_eq_room, ← hue_eq_room]
  cases v <;> cases w <;> simp [Nat.descFactorial, mul_comm]

/-- A fixed number of cards of a colour in the first `a` places is too much to ask. -/
lemma many_counts {b : ℕ → Bool} (hb : Both n b) {a : ℕ} (a0 : 0 < a) (an : a < n) (k : ℕ) :
    (n - 1).factorial ≤ #{σ : Equiv.Perm (Fin n) | ¬((deck σ).take a).countP b = k} := by
  classical
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨a, an⟩
  have xy : x ≠ y := fun h => by have := congrArg Fin.val h; simp [x, y] at this; omega
  have cnt : ∀ σ : Equiv.Perm (Fin n), ((deck σ).take a).countP b = ∑ i : Fin n, if (i : ℕ) < a ∧ b (σ i) = true then 1 else 0 := by
    intro σ
    have e : (deck σ).take a = ((List.finRange n).take a).map fun i => (σ i : ℕ) := by
      rw [deck, List.ofFn_eq_map, List.map_take]
    have e' : (List.finRange n).take a = (List.finRange n).filter fun i : Fin n => decide ((i : ℕ) < a) := by
      conv_rhs => rw [← List.take_append_drop a (List.finRange n)]
      rw [List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
      · intro i hi
        obtain ⟨j, hj, e⟩ := List.mem_drop_iff_getElem.mp hi
        rw [← e]; simp
      · intro i hi
        obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.mp hi
        rw [← e]; simp at hj ⊢; omega
    rw [e, e', List.countP_map, List.countP_filter, ← card_filter, card_def, filter_val]
    rw [← Multiset.countP_eq_card_filter]
    change _ = Multiset.countP _ (List.finRange n : Multiset (Fin n))
    rw [Multiset.coe_countP]
    refine List.countP_congr fun i _ => ?_
    simp [and_comm]
  -- exchanging the two places changes the number if their colours differ
  have move : ∀ σ : Equiv.Perm (Fin n), b (σ x) ≠ b (σ y) → ((deck σ).take a).countP b = k →
      ¬((deck (σ * Equiv.swap x y)).take a).countP b = k := by
    intro σ ne h h'
    rw [cnt, ← add_sum_erase _ _ (mem_univ x)] at h h'
    have same : ∑ i ∈ univ.erase x, (if (i : ℕ) < a ∧ b ((σ * Equiv.swap x y) i) = true then 1 else 0) =
        ∑ i ∈ univ.erase x, if (i : ℕ) < a ∧ b (σ i) = true then 1 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      by_cases iy : i = y
      · subst iy; simp [y]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hi) iy]
    rw [same] at h'
    have x0 : (x : ℕ) < a := a0
    simp only [x0, true_and, Equiv.Perm.mul_apply, Equiv.swap_apply_left] at h h'
    cases bx : b (σ x) <;> cases by' : b (σ y) <;> simp_all
  let A : Finset (Equiv.Perm (Fin n)) := {σ | ¬((deck σ).take a).countP b = k}
  let X : Finset (Equiv.Perm (Fin n)) := {σ | b (σ x) ≠ b (σ y)}
  have half : #X ≤ 2 * #A := by
    have : #(X \ A) ≤ #A := by
      refine card_le_card_of_injOn (fun σ => σ * Equiv.swap x y) (fun σ hσ => ?_) fun σ _ τ _ e => mul_right_cancel e
      have h := mem_sdiff.mp hσ
      simp only [X, A, mem_filter, mem_univ, true_and, not_not] at h
      simpa [A] using move σ h.1 h.2
    have := card_le_card_sdiff_add_card (s := X) (t := A)
    omega
  have sizes : #X = 2 * ((n - 2).factorial * (hue n b true * hue n b false)) := by
    have e : X = ({σ | b (σ x) = true ∧ b (σ y) = false} : Finset (Equiv.Perm (Fin n))) ∪
        ({σ | b (σ x) = false ∧ b (σ y) = true} : Finset (Equiv.Perm (Fin n))) := by
      ext σ; simp only [X, mem_filter, mem_univ, true_and, mem_union]
      cases b (σ x) <;> cases b (σ y) <;> simp
    rw [e, card_union_of_disjoint (disjoint_filter.mpr fun σ _ h h' => by simp [h.1] at h'), card_colours_two b xy, card_colours_two b xy]
    simp; ring
  have s := hue_add_hue n b true
  have s1 := hb.hue_pos true
  have s2 := hb.hue_pos false
  have : n - 1 ≤ hue n b true * hue n b false := by
    simp only [Bool.not_true] at s
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero s1.ne'
    obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero s2.ne'
    rw [hu, hw] at s ⊢
    have : u.succ * w.succ = u * w + u + w + 1 := by simp only [Nat.succ_eq_add_one]; ring
    omega
  have f : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    rw [show n - 2 = n - 1 - 1 by omega, Nat.mul_factorial_pred (by omega)]
  have := Nat.mul_le_mul_left (n - 2).factorial this
  change _ ≤ #A
  rw [f]; nlinarith

/-- At most one card of a common colour in a long stretch is too much to ask. -/
lemma many_few {b : ℕ → Bool} {v : Bool} {h p f : ℕ} (h3 : 3 ≤ h) (hn : n ≤ 2 * h + 1) (hs : h ≤ hue n b v) (hf : h ≤ f) (hp : p + f ≤ n) :
    (n - 1).factorial ≤ #{σ : Equiv.Perm (Fin n) | ¬(((deck σ).drop p).take f).countP (fun c => b c == v) ≤ 1} := by
  classical
  let x : Fin n := ⟨p, by omega⟩
  let y : Fin n := ⟨p + 1, by omega⟩
  have xy : x ≠ y := fun h => by have := congrArg Fin.val h; simp [x, y] at this
  have sub : ({σ | b (σ x) = v ∧ b (σ y) = v} : Finset (Equiv.Perm (Fin n))) ⊆
      ({σ | ¬(((deck σ).drop p).take f).countP (fun c => b c == v) ≤ 1} : Finset (Equiv.Perm (Fin n))) := by
    intro σ hσ
    obtain ⟨h1, h2⟩ := (mem_filter.mp hσ).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have l : (deck σ).length = n := by simp [deck]
    obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ f)
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega), show 2 + f = f + 1 + 1 by ring,
      List.take_succ_cons, List.take_succ_cons, List.countP_cons, List.countP_cons]
    have e1 : (deck σ)[p]'(by omega) = σ x := by simp [deck, x]
    have e2 : (deck σ)[p + 1]'(by omega) = σ y := by simp [deck, y]
    rw [e1, e2, h1, h2]; simp
  refine le_trans ?_ (card_le_card sub)
  rw [card_colours_two b xy]
  have f : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    rw [show n - 2 = n - 1 - 1 by omega, Nat.mul_factorial_pred (by omega)]
  simp only [ite_true]
  have : n - 1 ≤ hue n b v * (hue n b v - 1) :=
    calc n - 1 ≤ h * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul hs (by omega)
  rw [f, mul_comm]; exact Nat.mul_le_mul_left _ this

/-- A card at a place. -/
lemma many_place {g c : ℕ} (hg : g < n) (hc : c < n) :
    (n - 1).factorial ≤ #{σ : Equiv.Perm (Fin n) | ¬¬(deck σ)[g]? = some c} := by
  classical
  have e : ∀ σ : Equiv.Perm (Fin n), ¬¬(deck σ)[g]? = some c ↔ σ ⟨g, hg⟩ = ⟨c, hc⟩ := by
    intro σ; simp [deck, hg, Fin.ext_iff]
  simp only [e]
  have := card_value (n := n) ⟨g, hg⟩ ⟨c, hc⟩
  rw [← Nat.mul_factorial_pred (by omega : n ≠ 0)] at this
  exact (Nat.eq_of_mul_eq_mul_left (by omega) this).ge

/-! ### What is sure of one pile, after one action -/

section one_pile

variable {i j x : ι} {m : ℕ} {p q o : List ℕ → Prop} {X : Mixer}

lemma Sure.imp {P Q : (ι → List ℕ) → Prop} (hP : Sure T P) (h : IsLaw n T D) (e : ∀ S, Fits n S D → P S → Q S) : Sure T Q :=
  hP.mono h fun S hS a b => a (e S hS b)

lemma Sure.riffle (hp : Sure T fun S => p (S x)) (h : IsLaw n T D) (e : ∀ l l' : List ℕ, l'.Perm l → p l → p l') :
    Sure (fun f => T ((Action.riffle i).by X f)) fun S => p (S x) :=
  hp.by h X fun S S' _ hS ⟨l, hl, e'⟩ => by
    subst e'
    by_cases c : x = i
    · subst c; rw [update_self]; exact e _ _ hl hS
    · rwa [update_of_ne c]

lemma Sure.riffle_other (hp : Sure T fun S => p (S x)) (h : IsLaw n T D) (c : x ≠ i) :
    Sure (fun f => T ((Action.riffle i).by X f)) fun S => p (S x) :=
  hp.by h X fun S S' _ hS ⟨l, hl, e'⟩ => by subst e'; rwa [update_of_ne c]

lemma Sure.cut_left (hp : Sure T fun S => p (S i)) (h : IsLaw n T D) (e : ∀ l, p l → q (l.take m)) :
    Sure (fun f => T ((Action.cut i j m).by X f)) fun S => q (S i) :=
  hp.by h X fun S S' _ hS e' => by subst e'; rw [doCut_left]; exact e _ hS

lemma Sure.cut_right (hp : Sure T fun S => p (S i)) (h : IsLaw n T D) (hij : i ≠ j) (e : ∀ l, p l → q (l.drop m)) :
    Sure (fun f => T ((Action.cut i j m).by X f)) fun S => q (S j) :=
  hp.by h X fun S S' _ hS e' => by subst e'; rw [doCut_right hij]; exact e _ hS

lemma Sure.cut_other (hp : Sure T fun S => p (S x)) (h : IsLaw n T D) (hi : x ≠ i) (hj : x ≠ j) :
    Sure (fun f => T ((Action.cut i j m).by X f)) fun S => p (S x) :=
  hp.by h X fun S S' _ hS e' => by subst e'; rwa [doCut_other hi hj]

lemma Sure.stack_left (hp : Sure T fun S => p (S i)) (hq : Sure T fun S => q (S j)) (h : IsLaw n T D) (hij : i ≠ j)
    (e : ∀ l l' : List ℕ, l.length = (D i).length → l'.length = (D j).length → p l → q l' → o (l ++ l')) :
    Sure (fun f => T ((Action.stack i j).by X f)) fun S => o (S i) :=
  (hp.and hq h).by h X fun S S' hF hS e' => by
    subst e'; rw [doStack_left hij]; exact e _ _ (hF.length i) (hF.length j) hS.1 hS.2

lemma Sure.stack_top (hp : Sure T fun S => p (S i)) (h : IsLaw n T D) (hij : i ≠ j)
    (e : ∀ l l' : List ℕ, l.length = (D i).length → p l → o (l ++ l')) :
    Sure (fun f => T ((Action.stack i j).by X f)) fun S => o (S i) :=
  hp.by h X fun S S' hF hS e' => by subst e'; rw [doStack_left hij]; exact e _ _ (hF.length i) hS

lemma Sure.stack_bot (hq : Sure T fun S => q (S j)) (h : IsLaw n T D) (hij : i ≠ j)
    (e : ∀ l l' : List ℕ, l.length = (D i).length → l'.length = (D j).length → q l' → o (l ++ l')) :
    Sure (fun f => T ((Action.stack i j).by X f)) fun S => o (S i) :=
  hq.by h X fun S S' hF hS e' => by subst e'; rw [doStack_left hij]; exact e _ _ (hF.length i) (hF.length j) hS

lemma Sure.stack_right (h : IsLaw n T D) (e : p []) : Sure (fun f => T ((Action.stack i j).by X f)) fun S => p (S j) :=
  (Sure.of h (P := fun _ => True) fun _ _ => trivial).by h X fun S S' _ _ e' => by subst e'; rwa [doStack_right]

lemma Sure.stack_other (hp : Sure T fun S => p (S x)) (h : IsLaw n T D) (hi : x ≠ i) (hj : x ≠ j) :
    Sure (fun f => T ((Action.stack i j).by X f)) fun S => p (S x) :=
  hp.by h X fun S S' _ hS e' => by subst e'; rwa [doStack_other hi hj]

end one_pile

/-! ### Colours of a pile: all the same, known place by place, or known in number -/

/-- All cards of `l` have colour `v`. -/
def Plain (b : ℕ → Bool) (v : Bool) (l : List ℕ) : Prop := ∀ c ∈ l, b c = v

/-- The cards at places `p` to `p + s` of `l` have colour `v`. -/
def Stretch (b : ℕ → Bool) (v : Bool) (p s : ℕ) (l : List ℕ) : Prop := ∀ g c, p ≤ g → g < p + s → l[g]? = some c → b c = v

def Mono (T : ((ι → List ℕ) → ℝ) → ℝ) (b : ℕ → Bool) : Prop := ∀ x, ∃ v, Sure T fun S => Plain b v (S x)
def Laid (T : ((ι → List ℕ) → ℝ) → ℝ) (b : ℕ → Bool) : Prop := ∀ x, ∃ w, Sure T fun S => (S x).map b = w
def Counted (T : ((ι → List ℕ) → ℝ) → ℝ) (b : ℕ → Bool) : Prop := ∀ x, ∃ k, Sure T fun S => (S x).countP b = k

variable {b : ℕ → Bool} {v : Bool}

lemma Plain.perm {l l' : List ℕ} (e : l'.Perm l) (h : Plain b v l) : Plain b v l' := fun c hc => h c (e.mem_iff.mp hc)
lemma Plain.map {l : List ℕ} (h : Plain b v l) : l.map b = List.replicate l.length v :=
  List.eq_replicate_iff.mpr ⟨by simp, by simpa [Plain] using h⟩

lemma Sure.laid {x : ι} (hp : Sure T fun S => Plain b v (S x)) (h : IsLaw n T D) :
    Sure T fun S => (S x).map b = List.replicate (D x).length v :=
  hp.imp h fun S hS e => by rw [e.map, hS.length]

lemma countP_map (l : List ℕ) : l.countP b = (l.map b).countP id := by rw [List.countP_map]; rfl

lemma Mono.laid (hb : Mono T b) (h : IsLaw n T D) : Laid T b := fun x => (hb x).elim fun _ e => ⟨_, e.laid h⟩

lemma Laid.counted (hb : Laid T b) (h : IsLaw n T D) : Counted T b := fun x => (hb x).elim fun w e =>
  ⟨w.countP id, e.imp h fun S _ e => by rw [countP_map, e]⟩

section
variable {i j : ι} {m : ℕ} (X : Mixer)

lemma Mono.riffle (hb : Mono T b) (h : IsLaw n T D) : Mono (fun f => T ((Action.riffle i).by X f)) b := fun x =>
  (hb x).imp fun _ e => e.riffle h fun _ _ => Plain.perm

lemma Counted.riffle (hb : Counted T b) (h : IsLaw n T D) : Counted (fun f => T ((Action.riffle i).by X f)) b := fun x =>
  (hb x).imp fun _ e => Sure.riffle (p := fun l => l.countP b = _) e h fun _ _ hl e => (hl.countP_eq _).trans e

lemma Laid.cut (hb : Laid T b) (h : IsLaw n T D) (hij : i ≠ j) : Laid (fun f => T ((Action.cut i j m).by X f)) b := by
  intro x
  by_cases hi : x = i
  · subst hi
    exact (hb x).elim fun w e => ⟨w.take m, Sure.cut_left (p := fun l => l.map b = w) (q := fun l => l.map b = w.take m)
      e h fun l e => by rw [List.map_take, e]⟩
  by_cases hj : x = j
  · subst hj
    exact (hb i).elim fun w e => ⟨w.drop m, Sure.cut_right (p := fun l => l.map b = w) (q := fun l => l.map b = w.drop m)
      e h hij fun l e => by rw [List.map_drop, e]⟩
  · exact (hb x).imp fun w e => Sure.cut_other (p := fun l => l.map b = w) e h hi hj

lemma Laid.stack (hb : Laid T b) (h : IsLaw n T D) (hij : i ≠ j) : Laid (fun f => T ((Action.stack i j).by X f)) b := by
  intro x
  by_cases hi : x = i
  · subst hi
    obtain ⟨w, e⟩ := hb x
    obtain ⟨w', e'⟩ := hb j
    exact ⟨w ++ w', Sure.stack_left (p := fun l => l.map b = w) (q := fun l => l.map b = w') (o := fun l => l.map b = w ++ w')
      e e' h hij fun l l' _ _ e e' => by rw [List.map_append, e, e']⟩
  by_cases hj : x = j
  · subst hj; exact ⟨[], Sure.stack_right (p := fun l => l.map b = []) h rfl⟩
  · exact (hb x).imp fun w e => Sure.stack_other (p := fun l => l.map b = w) e h hi hj

lemma Counted.stack (hb : Counted T b) (h : IsLaw n T D) (hij : i ≠ j) :
    Counted (fun f => T ((Action.stack i j).by X f)) b := by
  intro x
  by_cases hi : x = i
  · subst hi
    obtain ⟨w, e⟩ := hb x
    obtain ⟨w', e'⟩ := hb j
    exact ⟨w + w', Sure.stack_left (p := fun l => l.countP b = w) (q := fun l => l.countP b = w')
      (o := fun l => l.countP b = w + w') e e' h hij fun l l' _ _ e e' => by rw [List.countP_append, e, e']⟩
  by_cases hj : x = j
  · subst hj; exact ⟨0, Sure.stack_right (p := fun l => l.countP b = 0) h rfl⟩
  · exact (hb x).imp fun w e => Sure.stack_other (p := fun l => l.countP b = w) e h hi hj

end

/-! ### Sizes -/

lemma Fits.mem {S : ι → List ℕ} (h : Fits n S D) {c : ℕ} (hc : c < n) : ∃ x, c ∈ S x := by
  have : c ∈ ∑ i, (S i : Multiset ℕ) := by rw [h.cards]; exact Multiset.mem_range.mpr hc
  simpa using this

lemma hue_le_length {t : List ℕ} (h : ∀ c < n, b c = v → c ∈ t) : hue n b v ≤ t.length :=
  (card_le_card fun c hc => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hc
    exact List.mem_toFinset.mpr (h c (mem_range.mp h1) h2)).trans (List.toFinset_card_le t)

lemma Fits.empty {S : ι → List ℕ} (h : Fits n S D) {x : ι} (hx : D x = []) : S x = [] :=
  List.length_eq_zero_iff.mp (by rw [h.length, hx]; rfl)

/-- Two piles of different colours show both colours. -/
lemma both_of (h : IsLaw n T D) {x y : ι} (hx : D x ≠ []) (hy : D y ≠ []) (sx : Sure T fun S => Plain b v (S x))
    (sy : Sure T fun S => Plain b (!v) (S y)) : Both n b := by
  obtain ⟨S, hS, e, e'⟩ := (sx.and sy h).exists h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (hS.ne_nil hx)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ (hS.ne_nil hy)
  intro u
  by_cases hu : u = v
  · exact ⟨c, hS.lt_of_mem hc, hu ▸ e c hc⟩
  · exact ⟨d, hS.lt_of_mem hd, by rw [e' d hd]; cases u <;> cases v <;> simp_all⟩

lemma Stretch.few {p s : ℕ} {l : List ℕ} (h : Stretch b v p s l) (hl : p + s ≤ l.length) :
    l.countP (fun c => b c == !v) ≤ l.length - s := by
  have e : l = l.take p ++ ((l.drop p).take s ++ (l.drop p).drop s) := by simp
  have z : ((l.drop p).take s).countP (fun c => b c == !v) = 0 := by
    rw [List.countP_eq_zero]
    intro c hc
    obtain ⟨g, hg, e⟩ := List.mem_take_iff_getElem.mp hc
    have hg' : g < s ∧ p + g < l.length := by simp at hg; omega
    have := h (p + g) c (by omega) (by omega) (by rw [← e, List.getElem?_eq_getElem hg'.2, List.getElem_drop])
    rw [this]; cases v <;> simp
  have a := List.countP_le_length (p := fun c => b c == !v) (l := l.take p)
  have c := List.countP_le_length (p := fun c => b c == !v) (l := (l.drop p).drop s)
  conv_lhs => rw [e]
  rw [List.countP_append, List.countP_append, z]
  simp only [List.length_take, List.length_drop] at a c
  omega

/-! ### The cases -/

/-- What is known after `k ≤ 3` cuts. -/
inductive Stage₄ (n cap : ℕ) (T : ((ι → List ℕ) → ℝ) → ℝ) (D : ι → List (Option ℕ)) : ℕ → Prop
  /-- A new deck. -/
  | zero (r : ι) : D = newView n r → Stage₄ n cap T D 0
  /-- Two fixed sets of cards.  A pile over the cap was never riffled. -/
  | halves (f : ℕ → ι) : live D = 2 → (Sure T fun S => ∀ x, ∀ c ∈ S x, f c = x) →
      (∀ x, cap < (D x).length → none ∉ D x) → Stage₄ n cap T D 1
  /-- They were stacked. -/
  | joined (r : ι) (a : ℕ) (b : ℕ → Bool) : Whole n D r → 0 < a → a < n → Both n b →
      (Sure T fun S => Stretch b true 0 a (S r) ∧ Stretch b false a (n - a) (S r)) →
      (cap < a → none ∉ (D r).take a) → (cap < n - a → none ∉ (D r).drop a) → Stage₄ n cap T D 1
  /-- Three fixed sets. -/
  | fixed (f : ℕ → ι) : live D = 3 → (Sure T fun S => ∀ x, ∀ c ∈ S x, f c = x) → Stage₄ n cap T D 2
  /-- Three piles, two of them from one half that fits in a hand. -/
  | three (b : ℕ → Bool) (v : Bool) (w : ι) : live D = 3 → D w ≠ [] → Both n b → (Sure T fun S => Plain b (!v) (S w)) →
      (∀ x ≠ w, Sure T fun S => Plain b v (S x)) → n ≤ hue n b (!v) + cap → Stage₄ n cap T D 2
  /-- Two piles, each of one colour. -/
  | two (b : ℕ → Bool) : live D = 2 → Both n b → Mono T b → Stage₄ n cap T D 2
  /-- Two piles, one of one colour, the other not riffled. -/
  | split (b : ℕ → Bool) (v : Bool) (y : ι) : live D = 2 → D y ≠ [] → Both n b → (Sure T fun S => Plain b v (S y)) →
      Laid T b → n ≤ hue n b (!v) + cap → Stage₄ n cap T D 2
  /-- The other was riffled, so `y` is long. -/
  | loose (b : ℕ → Bool) (v : Bool) (y : ι) : live D = 2 → D y ≠ [] → Both n b → (Sure T fun S => Plain b v (S y)) →
      Counted T b → n ≤ hue n b (!v) + cap → n ≤ (D y).length + cap → Stage₄ n cap T D 2
  /-- One pile, of known colours. -/
  | laid (r : ι) (b : ℕ → Bool) : Whole n D r → Both n b → Laid T b → Stage₄ n cap T D 2
  /-- One pile, with a long stretch of one colour at an end. -/
  | whole (r : ι) (b : ℕ → Bool) (v : Bool) (p s : ℕ) : Whole n D r → Both n b → (Sure T fun S => Stretch b v p s (S r)) →
      n ≤ hue n b (!v) + cap → n ≤ s + cap → p + s ≤ n → (p = 0 ∨ p + s = n) → Stage₄ n cap T D 2
  /-- Each pile has a known number of cards of each colour. -/
  | counts (b : ℕ → Bool) : 2 ≤ live D → Both n b → Counted T b → Stage₄ n cap T D 3
  /-- Three piles, of which `y` is long and has one colour. -/
  | rest (b : ℕ → Bool) (v : Bool) (y : ι) : live D = 3 → D y ≠ [] → Both n b → (Sure T fun S => Plain b v (S y)) →
      n ≤ hue n b (!v) + cap → n ≤ (D y).length + cap → Stage₄ n cap T D 3
  /-- One of two piles lacks a card. -/
  | lacks (z : ι) (c : ℕ) : live D = 2 → D z ≠ [] → c < n → (Sure T fun S => c ∉ S z) → Stage₄ n cap T D 3
  /-- A place in a pile that is too big to riffle lacks a card. -/
  | hole (z : ι) (g c : ℕ) : live D = 2 → cap < (D z).length → g < (D z).length → c < n →
      (Sure T fun S => ¬(S z)[g]? = some c) → Stage₄ n cap T D 3
  /-- A pile of half the deck has at most one card of a common colour. -/
  | few (z : ι) (b : ℕ → Bool) (v : Bool) : live D = 2 → (Sure T fun S => (S z).countP (fun c => b c == v) ≤ 1) →
      cap ≤ (D z).length → n ≤ 2 * (cap - 1) + 1 → cap - 1 ≤ hue n b v → Stage₄ n cap T D 3
  /-- One pile, far from uniform. -/
  | done (r : ι) : Whole n D r → 1 / n ≤ lawTV n T r → Stage₄ n cap T D 3

/-- Two piles, one with a long stretch of one colour. -/
lemma Stage₄.of_stretch (h : IsLaw n T D) (big : 2 * cap ≤ n + 1) (c4 : 4 ≤ cap) {z : ι} {p s : ℕ} (hL : live D = 2) (hb : Both n b)
    (hz : Sure T fun S => Stretch b v p s (S z)) (hv : n ≤ hue n b (!v) + cap) (hs : n ≤ s + cap)
    (lt : s < (D z).length) (le : p + s ≤ (D z).length) : Stage₄ n cap T D 3 := by
  obtain ⟨c, hc, e⟩ := hb (!v)
  by_cases hcap : cap < (D z).length
  · refine .hole z p c hL hcap (by omega) hc (hz.imp h fun S hS st e' => ?_)
    have := st p c le_rfl (by omega) e'
    rw [e] at this; cases v <;> simp at this
  · refine .few z b (!v) hL (hz.imp h fun S hS st => ?_) (by omega) (by omega) (by omega)
    have := st.few (by rw [hS.length]; exact le)
    rw [hS.length] at this; omega

/-- A pile of known cards and the rest. -/
lemma Stage₄.of_known (h : IsLaw n T D) {y : ι} (hL : live D = 2) (hy : D y ≠ []) (known : none ∉ D y) : Stage₄ n cap T D 2 := by
  classical
  have mem : ∀ S, Fits n S D → ∀ c, some c ∈ D y ↔ c ∈ S y := by
    intro S hS c
    constructor
    · intro hc
      obtain ⟨g, hg, e⟩ := List.mem_iff_getElem.mp hc
      have hg' : g < (S y).length := by rw [hS.length]; exact hg
      have := (hS.known y).get hg' hg c (by simpa using e)
      exact List.mem_iff_getElem.mpr ⟨g, hg', by simpa using this⟩
    · intro hc
      obtain ⟨g, hg, e⟩ := List.mem_iff_getElem.mp hc
      have hg' : g < (D y).length := by rw [← hS.length]; exact hg
      cases o : (D y)[g] with
      | none => exact (known (o ▸ List.getElem_mem hg')).elim
      | some d =>
        have := (hS.known y).get hg hg' d (by simpa using o)
        have : c = d := by rw [← e]; simpa using this
        rw [this, ← o]; exact List.getElem_mem hg'
  obtain ⟨z, hz, zy⟩ : ∃ z, D z ≠ [] ∧ z ≠ y := by
    by_contra c
    push Not at c
    have : live D ≤ #({y} : Finset ι) := by
      rw [live_eq]; exact card_le_card fun x hx => by simpa using c x (by simpa using hx)
    rw [card_singleton] at this; omega
  have sy : Sure T fun S => Plain (fun c => decide (some c ∈ D y)) true (S y) :=
    Sure.of h fun S hS c hc => by simpa using (mem S hS c).mpr hc
  have so : ∀ x ≠ y, Sure T fun S => Plain (fun c => decide (some c ∈ D y)) (!true) (S x) := fun x hx =>
    Sure.of h fun S hS c hc => by simpa using fun e => hS.disjoint hx hc ((mem S hS c).mp e)
  refine .two _ hL (both_of h hy hz sy (so z zy)) fun x => ?_
  by_cases hx : x = y
  · exact ⟨true, hx ▸ sy⟩
  · exact ⟨_, so x hx⟩

section step
variable {k : ℕ} {X : Mixer}

lemma view_riffle_len (i x : ι) : ((Action.riffle i).view D x).length = (D x).length := by
  by_cases c : x = i
  · subst c; simp [Action.view]
  · simp [Action.view, c]

lemma view_riffle_ne {i x : ι} : (Action.riffle i).view D x ≠ [] ↔ D x ≠ [] := by
  rw [← List.length_pos_iff, view_riffle_len, List.length_pos_iff]

/-- Riffles do no harm: only a pile that fits in a hand loses its order. -/
lemma Stage₄.riffle (hcap : cap < n) (h : IsLaw n T D) (st : Stage₄ n cap T D k) {i : ι}
    (ha : (Action.riffle i).Legal cap D) : Stage₄ n cap (fun f => T ((Action.riffle i).by X f)) ((Action.riffle i).view D) k := by
  have h' := h.stepBy X ha
  have hl : live ((Action.riffle i).view D) = live D := by simpa [Action.stackCount, Action.cutCount] using live_step ha
  have hi : D i ≠ [] := List.ne_nil_of_length_pos (by have := ha.1; omega)
  have hc := ha.2
  cases st with
  | zero r e => subst e; exact ((whole_newView n r).no_riffle hcap ha).elim
  | halves f hL hf hk =>
    refine .halves f (hl.trans hL) (hf.by h X fun S S' _ hS ⟨l, hl, e⟩ x c hc => ?_) fun x hx => ?_
    · subst e
      by_cases hxi : x = i
      · subst hxi; rw [update_self] at hc; exact hS x c (hl.mem_iff.mp hc)
      · rw [update_of_ne hxi] at hc; exact hS x c hc
    · rw [view_riffle_len] at hx
      have hxi : x ≠ i := fun e => by subst e; omega
      simpa [Action.view, hxi] using hk x hx
  | joined r _ _ hw => exact (hw.no_riffle hcap ha).elim
  | fixed f hL hf =>
    refine .fixed f (hl.trans hL) (hf.by h X fun S S' _ hS ⟨l, hl, e⟩ x c hc => ?_)
    subst e
    by_cases hxi : x = i
    · subst hxi; rw [update_self] at hc; exact hS x c (hl.mem_iff.mp hc)
    · rw [update_of_ne hxi] at hc; exact hS x c hc
  | three b v w hL hw hb sw so hv =>
    exact .three b v w (hl.trans hL) (view_riffle_ne.mpr hw) hb (sw.riffle h fun _ _ => Plain.perm)
      (fun x hx => (so x hx).riffle h fun _ _ => Plain.perm) hv
  | two b hL hb hm => exact .two b (hl.trans hL) hb (hm.riffle X h)
  | split b v y hL hy hb sy hd hv =>
    have sy' := Sure.riffle (X := X) (i := i) sy h fun _ _ => Plain.perm
    by_cases hyi : y = i
    · refine .split b v y (hl.trans hL) (view_riffle_ne.mpr hy) hb sy' (fun x => ?_) hv
      by_cases hx : x = y
      · subst hx; exact ⟨_, sy'.laid h'⟩
      · exact (hd x).imp fun w e => Sure.riffle_other (p := fun l => l.map b = w) e h (hyi ▸ hx)
    · obtain ⟨S, hS⟩ := h.exists
      have := len_two hS hL hy hi hyi
      exact .loose b v y (hl.trans hL) (view_riffle_ne.mpr hy) hb sy' ((hd.counted h).riffle X h) hv
        (by rw [view_riffle_len]; omega)
  | loose b v y hL hy hb sy hd hv hs =>
    exact .loose b v y (hl.trans hL) (view_riffle_ne.mpr hy) hb (sy.riffle h fun _ _ => Plain.perm) (hd.riffle X h) hv
      (by rwa [view_riffle_len])
  | laid r _ hw => exact (hw.no_riffle hcap ha).elim
  | whole r _ _ _ _ hw => exact (hw.no_riffle hcap ha).elim
  | counts b hL hb hd => exact .counts b (hl ▸ hL) hb (hd.riffle X h)
  | rest b v y hL hy hb sy hv hs =>
    exact .rest b v y (hl.trans hL) (view_riffle_ne.mpr hy) hb (sy.riffle h fun _ _ => Plain.perm) hv
      (by rwa [view_riffle_len])
  | lacks z c hL hz hc hN =>
    exact .lacks z c (hl.trans hL) (view_riffle_ne.mpr hz) hc (Sure.riffle (p := fun l => c ∉ l) hN h fun _ _ e hc => mt e.mem_iff.mp hc)
  | hole z g c hL hz hg hc hN =>
    have hzi : z ≠ i := fun e => by subst e; omega
    exact .hole z g c (hl.trans hL) (by rwa [view_riffle_len]) (by rwa [view_riffle_len]) hc
      (Sure.riffle_other (p := fun l => ¬l[g]? = some c) hN h hzi)
  | few z b v hL hN hz hn hs =>
    exact .few z b v (hl.trans hL) (Sure.riffle (p := fun l => l.countP (fun c => b c == v) ≤ 1) hN h fun _ _ e hc => (e.countP_eq _).trans_le hc)
      (by rwa [view_riffle_len]) hn hs
  | done r hw => exact (hw.no_riffle hcap ha).elim

lemma Stretch.take {p s m : ℕ} {l : List ℕ} (h : Stretch b v p s l) : Stretch b v p s (l.take m) := fun g c h1 h2 e =>
  h g c h1 h2 (by
    obtain ⟨hg, e⟩ := List.getElem?_eq_some_iff.mp e
    rw [← e, List.getElem_take]; exact List.getElem?_eq_getElem _)

lemma Stretch.drop {p s m : ℕ} {l : List ℕ} (h : Stretch b v p s l) (hm : m ≤ p) : Stretch b v (p - m) s (l.drop m) :=
  fun g c h1 h2 e => h (m + g) c (by omega) (by omega) (by rwa [List.getElem?_drop] at e)

lemma Stretch.plain_take {s m : ℕ} {l : List ℕ} (h : Stretch b v 0 s l) (hm : m ≤ s) : Plain b v (l.take m) := fun c hc => by
  obtain ⟨g, hg, e⟩ := List.mem_take_iff_getElem.mp hc
  exact h g c (by omega) (by omega) (by rw [← e]; exact List.getElem?_eq_getElem _)

lemma Stretch.plain_drop {p s m : ℕ} {l : List ℕ} (h : Stretch b v p s l) (hl : l.length = p + s) (hm : p ≤ m) :
    Plain b v (l.drop m) := fun c hc => by
  obtain ⟨g, hg, e⟩ := List.mem_drop_iff_getElem.mp hc
  exact h (m + g) c (by omega) (by omega) (by rw [← e]; exact List.getElem?_eq_getElem _)

lemma Plain.stretch {l : List ℕ} (h : Plain b v l) (p s : ℕ) : Stretch b v p s l := fun _ c _ _ e => h c (List.mem_of_getElem? e)

/-- Two blocks of plain colours are laid. -/
lemma map_blocks {a : ℕ} {l : List ℕ} (h : Stretch b true 0 a l ∧ Stretch b false a (n - a) l) (hl : l.length = n) (ha : a ≤ n) :
    l.map b = List.replicate a true ++ List.replicate (n - a) false := by
  conv_lhs => rw [← List.take_append_drop a l]
  rw [List.map_append, (h.1.plain_take le_rfl).map, (h.2.plain_drop (by omega) le_rfl).map]
  simp [hl, ha]

lemma laid_whole {r : ι} (hw : Whole n D r) (h : IsLaw n T D) {w : List Bool} (hr : Sure T fun S => (S r).map b = w) : Laid T b := fun x => by
  by_cases hx : x = r
  · exact ⟨w, hx ▸ hr⟩
  · exact ⟨[], Sure.of h fun S hS => by rw [hS.empty (hw.2 x hx)]; rfl⟩

/-- A cut.  Before the third one something is known of the colours of each pile, except for a pile that was riffled after a
stack; that one is short. -/
lemma Stage₄.cut (hcap : cap < n) (big : 2 * cap ≤ n + 1) (c4 : 4 ≤ cap) (h : IsLaw n T D) (st : Stage₄ n cap T D k) {i j : ι} {m : ℕ}
    (ha : (Action.cut i j m).Legal cap D) (hk : k + 1 ≤ 3) :
    Stage₄ n cap (fun f => T ((Action.cut i j m).by X f)) ((Action.cut i j m).view D) (k + 1) := by
  classical
  have h' := h.stepBy X ha
  have hl : live ((Action.cut i j m).view D) = live D + 1 := by simpa [Action.stackCount, Action.cutCount] using live_step ha
  obtain ⟨hij, hj, hm0, hm⟩ := ha
  have hi : D i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have li : ((Action.cut i j m).view D i).length = m := by simp [Action.view]; omega
  have lj : ((Action.cut i j m).view D j).length = (D i).length - m := by simp [Action.view, doCut_right hij]
  have ni : (Action.cut i j m).view D i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have nj : (Action.cut i j m).view D j ≠ [] := List.ne_nil_of_length_pos (by omega)
  have other : ∀ x, x ≠ i → x ≠ j → (Action.cut i j m).view D x = D x := fun x hi hj => doCut_other hi hj
  -- all is well if the colours are known place by place
  have good : ∀ b, 1 ≤ live D → Both n b → Laid T b →
      Stage₄ n cap (fun f => T ((Action.cut i j m).by X f)) ((Action.cut i j m).view D) 3 := fun b hL hb hd =>
    .counts b (by omega) hb ((hd.cut X h hij).counted h')
  have single : ∀ {r}, Whole n D r → live D = 1 := fun {r} hw => by
    rw [live, sum_eq_single r (fun x _ hx => by simp [hw.2 x hx, alive]) (by simp), alive, hw.1]; omega
  cases st with
  | zero r e =>
    subst e
    obtain rfl := (whole_newView n r).eq hi
    rw [live_newView (by omega)] at hl
    refine .halves (fun c => if c < m then i else j) hl ((Sure.of h (P := fun S => S i = List.range n) fun S hS => fits_newView hS).by h X
      fun S S' hS e e' x c hc => ?_) fun x _ => ?_
    · subst e'
      by_cases hxi : x = i
      · subst hxi
        rw [doCut_left, e, List.take_range, List.mem_range] at hc
        exact ite_eq_left (by omega)
      by_cases hxj : x = j
      · subst hxj
        rw [doCut_right hij, e, List.mem_drop_iff_getElem] at hc
        obtain ⟨g, hg, e⟩ := hc
        simp at e; exact ite_eq_right (by omega)
      · rw [doCut_other hxi hxj, hS.empty (onePile_other hxi _)] at hc
        simp at hc
    · have : none ∉ newView n i i := by simp [onePile_same]
      by_cases hxi : x = i
      · subst hxi; rw [Action.view, doCut_left]; exact fun e => this (List.mem_of_mem_take e)
      by_cases hxj : x = j
      · subst hxj; rw [Action.view, doCut_right hij]; exact fun e => this (List.mem_of_mem_drop e)
      · rw [other x hxi hxj, show newView n i x = [] from onePile_other hxi _]; simp
  | halves f hL hf hd =>
    by_cases big : cap < (D i).length
    · have known := hd i big
      have mem : ∀ S, Fits n S D → ∀ c, some c ∈ (D i).take m ↔ c ∈ (S i).take m := by
        intro S hS c
        have e : D i = (S i).map some := by
          refine List.ext_getElem (by simp [hS.length]) fun g hg hg' => ?_
          have hg'' : g < (S i).length := by simpa using hg'
          rw [List.getElem_map]
          cases o : (D i)[g] with
          | none => exact (known (o ▸ List.getElem_mem hg)).elim
          | some d =>
            have := (hS.known i).get hg'' hg d (by simpa using o)
            simpa using this.symm
        rw [e, ← List.map_take]; exact List.mem_map_of_injective (Option.some_injective _)
      refine .fixed (fun c => if some c ∈ (D i).take m then i else if f c = i then j else f c) (by omega)
        (hf.by h X fun S S' hS e e' x c hc => ?_)
      subst e'
      by_cases hxi : x = i
      · subst hxi; rw [doCut_left] at hc; exact ite_eq_left ((mem S hS c).mpr hc)
      by_cases hxj : x = j
      · subst hxj
        rw [doCut_right hij] at hc
        have hn : ¬some c ∈ (D i).take m := fun q => by
          have nd := hS.nodup i
          rw [← List.take_append_drop m (S i)] at nd
          exact (List.disjoint_of_nodup_append nd) ((mem S hS c).mp q) hc
        rw [ite_eq_right hn, ite_eq_left (e i c (List.mem_of_mem_drop hc))]
      · rw [doCut_other hxi hxj] at hc
        have hn : ¬some c ∈ (D i).take m := fun q =>
          hS.disjoint hxi hc (List.mem_of_mem_take ((mem S hS c).mp q))
        rw [ite_eq_right hn, ite_eq_right (by rw [e x c hc]; exact hxi), e x c hc]
    · obtain ⟨w, hw, hwi⟩ : ∃ w, D w ≠ [] ∧ w ≠ i := by
        by_contra c
        push Not at c
        have : live D ≤ #({i} : Finset ι) := by
          rw [live_eq]; exact card_le_card fun x hx => by simpa using c x (by simpa using hx)
        rw [card_singleton] at this; omega
      have hwj : w ≠ j := fun e => hw (e ▸ hj)
      have si : Sure T fun S => Plain (fun c => decide (f c = i)) true (S i) := hf.imp h fun S hS e c hc => by simpa using e i c hc
      have sw : Sure T fun S => Plain (fun c => decide (f c = i)) (!true) (S w) := hf.imp h fun S hS e c hc => by
        simpa [e w c hc] using hwi
      have sz : hue n (fun c => decide (f c = i)) true ≤ cap := by
        obtain ⟨S, hS, e⟩ := hf.exists h
        refine (hue_le_length (t := S i) fun c hc hb => ?_).trans (by rw [hS.length]; omega)
        obtain ⟨x, hx⟩ := hS.mem hc
        have := e x c hx
        simp at hb; rw [← hb, this]; exact hx
      have := hue_add_hue n (fun c => decide (f c = i)) true
      refine .three _ true w (by omega) (by rwa [other w hwi hwj]) (both_of h hi hw si sw) (sw.cut_other h hwi hwj) (fun x hx => ?_) (by omega)
      by_cases hxi : x = i
      · subst hxi; exact si.cut_left h fun l e c hc => e c (List.mem_of_mem_take hc)
      by_cases hxj : x = j
      · subst hxj; exact si.cut_right h hij fun l e c hc => e c (List.mem_of_mem_drop hc)
      · refine Sure.cut_other (p := Plain _ _) (Sure.of h fun S hS => ?_) h hxi hxj
        rw [hS.empty (by_contra fun c => (of_two hL hi hw c hwi.symm).elim hxi hx)]
        simp [Plain]
  | joined r a b hw ha0 han hb hs ht hd =>
    obtain rfl := hw.eq hi
    have hL := single hw
    have hn := hw.1
    have hlaid : Laid T b := laid_whole hw h (hs.imp h fun S hS e => map_blocks e ((hS.length i).trans hn) han.le)
    have bound : ∀ v, hue n b v ≤ if v then a else n - a := by
      intro v
      obtain ⟨S, hS, e, e'⟩ := hs.exists h
      have hlen := (hS.length i).trans hn
      have all : ∀ c < n, c ∈ S i := fun c hc => by
        obtain ⟨x, hx⟩ := hS.mem hc
        by_cases c : x = i
        · exact c ▸ hx
        · rw [hS.empty (hw.2 x c)] at hx; simp at hx
      have split : ∀ c < n, c ∈ (S i).take a ∨ c ∈ (S i).drop a := fun c hc => by
        rw [← List.mem_append, List.take_append_drop]; exact all c hc
      cases v with
      | true =>
        refine (hue_le_length (t := (S i).take a) fun c hc hbc => (split c hc).resolve_right fun q => ?_).trans (by simp)
        have := e'.plain_drop (by omega) le_rfl c q
        simp [hbc] at this
      | false =>
        refine (hue_le_length (t := (S i).drop a) fun c hc hbc => (split c hc).resolve_left fun q => ?_).trans (by simp [hlen])
        have := e.plain_take le_rfl c q
        simp [hbc] at this
    have sum := hue_add_hue n b true
    have b1 := bound true
    have b2 := bound false
    simp only [ite_true, Bool.false_eq_true, ite_false, Bool.not_true] at b1 b2 sum
    rcases le_total m a with hma | hma
    · by_cases big : cap < a
      · refine .of_known h' (y := i) (by omega) ni ?_
        rw [Action.view, doCut_left]
        refine fun e => ht big ?_
        rw [show m = min m a by omega, ← List.take_take] at e
        exact List.mem_of_mem_take e
      · exact .split b true i (by omega) ni hb (Sure.cut_left (p := fun l => Stretch b true 0 a l ∧ Stretch b false a (n - a) l) (q := Plain b true) hs h fun l e => e.1.plain_take hma) (hlaid.cut X h hij)
          (by simp only [Bool.not_true]; omega)
    · by_cases big : cap < n - a
      · refine .of_known h' (y := j) (by omega) nj ?_
        rw [Action.view, doCut_right hij]
        refine fun e => hd big ?_
        rw [show m = a + (m - a) by omega, ← List.drop_drop] at e
        exact List.mem_of_mem_drop e
      · refine .split b false j (by omega) nj hb ?_ (hlaid.cut X h hij) (by simp only [Bool.not_false]; omega)
        exact Sure.cut_right (p := fun l => l.length = n ∧ Stretch b false a (n - a) l) (hs.imp h fun S hS e => ⟨(hS.length i).trans hn, e.2⟩)
          h hij fun l e => e.2.plain_drop (by omega) hma
  | fixed f hL hf =>
    obtain ⟨w, hw, hwi, -⟩ := exists_third hL i i
    have mono : Mono T fun c => decide (f c = i) := fun x => ⟨decide (x = i), hf.imp h fun S hS e c hc => by simp only [e x c hc]⟩
    refine good _ (by omega) (both_of (v := true) h hi hw (hf.imp h fun S hS e c hc => by simpa using e i c hc)
      (hf.imp h fun S hS e c hc => by simpa [e w c hc] using hwi)) (mono.laid h)
  | three b v w hL hw hb sw so hv =>
    refine good b (by omega) hb (Mono.laid (fun x => ?_) h)
    by_cases hx : x = w
    · exact ⟨_, hx ▸ sw⟩
    · exact ⟨_, so x hx⟩
  | two b hL hb hd => exact good b (by omega) hb (hd.laid h)
  | split b v y hL hy hb sy hd hv => exact good b (by omega) hb hd
  | laid r b hw hb hd => exact good b (single hw).ge hb hd
  | loose b v y hL hy hb sy hd hv hs =>
    have hyj : y ≠ j := fun e => hy (e ▸ hj)
    by_cases hyi : y = i
    · subst hyi
      refine .counts b (by omega) hb fun x => ?_
      have hs := sy.laid h
      by_cases hxi : x = y
      · subst hxi
        exact ⟨_, Sure.cut_left (p := fun l => l.map b = _) (q := fun l => l.countP b = _) hs h fun l e => by
          rw [countP_map, List.map_take, e]⟩
      by_cases hxj : x = j
      · subst hxj
        exact ⟨_, Sure.cut_right (p := fun l => l.map b = _) (q := fun l => l.countP b = _) hs h hij fun l e => by
          rw [countP_map, List.map_drop, e]⟩
      · exact (hd x).imp fun w e => Sure.cut_other (p := fun l => l.countP b = w) e h hxi hxj
    · exact .rest b v y (by omega) (by rwa [other y hyi hyj]) hb (sy.cut_other h hyi hyj) hv (by rwa [other y hyi hyj])
  | whole r b v p s hw hb hs hv hsn hps he =>
    obtain rfl := hw.eq hi
    have hL := single hw
    have hn := hw.1
    obtain ⟨c, hc, e⟩ := hb (!v)
    have not : ∀ {l}, Plain b v l → c ∉ l := fun q hc => by have := q c hc; rw [e] at this; cases v <;> simp at this
    have hs' : Sure T fun S => (S i).length = n ∧ Stretch b v p s (S i) := hs.imp h fun S hS e => ⟨(hS.length i).trans hn, e⟩
    rcases he with rfl | he
    · by_cases hm : m ≤ s
      · exact .lacks i c (by omega) ni hc (hs.cut_left (q := fun l => c ∉ l) h fun l e => not (e.plain_take hm))
      · exact .of_stretch h' big c4 (z := i) (p := 0) (s := s) (by omega) hb (hs.cut_left h fun l e => e.take) hv hsn (by omega) (by omega)
    · by_cases hm : p ≤ m
      · exact .lacks j c (by omega) nj hc (hs'.cut_right (p := fun l => l.length = n ∧ Stretch b v p s l) (q := fun l => c ∉ l) h hij
          fun l e => not (e.2.plain_drop (by omega) hm))
      · exact .of_stretch h' big c4 (z := j) (p := p - m) (s := s) (by omega) hb (hs.cut_right h hij fun l e => e.drop (by omega)) hv hsn
          (by omega) (by omega)
  | counts => omega
  | rest => omega
  | lacks => omega
  | hole => omega
  | few => omega
  | done => omega

lemma Plain.stretch_left {l l' : List ℕ} {a : ℕ} (h : Plain b v l) (ha : l.length = a) : Stretch b v 0 a (l ++ l') := fun g c _ h2 e =>
  h c (List.mem_of_getElem? (by rwa [List.getElem?_append_left (by omega)] at e))

lemma Plain.stretch_right {l l' : List ℕ} {a s : ℕ} (h : Plain b v l') (ha : l.length = a) : Stretch b v a s (l ++ l') := fun g c h1 _ e =>
  h c (List.mem_of_getElem? (by rwa [List.getElem?_append_right (by omega)] at e))

/-- A stack.  The one that leaves a single pile after three cuts shows that the deck is far from uniform. -/
lemma Stage₄.stack (big : 2 * cap ≤ n + 1) (c4 : 4 ≤ cap) (h : IsLaw n T D) (st : Stage₄ n cap T D k) {i j : ι}
    (ha : (Action.stack i j).Legal cap D) :
    Stage₄ n cap (fun f => T ((Action.stack i j).by X f)) ((Action.stack i j).view D) k := by
  classical
  have h' := h.stepBy X ha
  have hl : live ((Action.stack i j).view D) + 1 = live D := by simpa [Action.stackCount, Action.cutCount] using live_step ha
  have ha' := ha
  obtain ⟨hij, hi, hj⟩ := ha
  have li := List.length_pos_of_ne_nil hi
  have lj := List.length_pos_of_ne_nil hj
  have vi : (Action.stack i j).view D i = D i ++ D j := doStack_left hij
  have len : ((Action.stack i j).view D i).length = (D i).length + (D j).length := by rw [vi, List.length_append]
  have ni : (Action.stack i j).view D i ≠ [] := List.ne_nil_of_length_pos (by omega)
  have other : ∀ x, x ≠ i → x ≠ j → (Action.stack i j).view D x = D x := fun x hi hj => doStack_other hi hj
  have one : live D = 2 → Whole n ((Action.stack i j).view D) i ∧ (D i).length + (D j).length = n := fun hL => by
    obtain ⟨S, hS⟩ := h'.exists
    obtain ⟨r, hr⟩ := whole_of_live hS (by omega)
    obtain rfl := hr.eq ni
    exact ⟨hr, len ▸ hr.1⟩
  -- the last stack
  have last : ∀ {P : List ℕ → Prop} [DecidablePred fun σ : Equiv.Perm (Fin n) => ¬P (deck σ)], live D = 2 → (Sure (fun f => T ((Action.stack i j).by X f)) fun S => P (S i)) →
      (n - 1).factorial ≤ #{σ : Equiv.Perm (Fin n) | ¬P (deck σ)} →
      Stage₄ n cap (fun f => T ((Action.stack i j).by X f)) ((Action.stack i j).view D) 3 := fun {P} _ hL hP many =>
    .done i (one hL).1 (tv_ge_of_sure h' (one hL).1 hP (by have := (one hL).2; omega) many)
  cases st with
  | zero r e => subst e; exact ((whole_newView n r).no_stack ha').elim
  | joined r _ _ hw => exact (hw.no_stack ha').elim
  | laid r _ hw => exact (hw.no_stack ha').elim
  | whole r _ _ _ _ hw => exact (hw.no_stack ha').elim
  | done r hw => exact (hw.no_stack ha').elim
  | halves f hL hf hd =>
    obtain ⟨hw, hn⟩ := one hL
    have si : Sure T fun S => Plain (fun c => decide (f c = i)) true (S i) := hf.imp h fun S hS e c hc => by simpa using e i c hc
    have sj : Sure T fun S => Plain (fun c => decide (f c = i)) false (S j) := hf.imp h fun S hS e c hc => by
      simpa [e j c hc] using hij.symm
    refine .joined i (D i).length (fun c => decide (f c = i)) hw li (by omega) (both_of (v := true) h hi hj si sj)
      (Sure.stack_left (o := fun l => Stretch (fun c => decide (f c = i)) true 0 (D i).length l ∧
          Stretch (fun c => decide (f c = i)) false (D i).length (n - (D i).length) l) si sj h hij
        fun l l' e _ p p' => ⟨p.stretch_left e, p'.stretch_right e⟩) (fun hc => ?_) fun hc => ?_
    · rw [vi, List.take_left']; exacts [hd i hc, rfl]
    · rw [vi, List.drop_left']; exacts [hd j (by omega), rfl]
  | fixed f hL hf =>
    obtain ⟨z, hz, hzi, hzj⟩ := exists_third hL i j
    have so : ∀ x ≠ z, Sure T fun S => Plain (fun c => decide (f c = z)) false (S x) := fun x hx =>
      hf.imp h fun S hS e c hc => by simpa [e x c hc] using hx
    have sz : Sure T fun S => Plain (fun c => decide (f c = z)) true (S z) := hf.imp h fun S hS e c hc => by simpa using e z c hc
    refine .two (fun c => decide (f c = z)) (by omega) (both_of (v := true) h hz hi sz (so i hzi.symm)) fun x => ?_
    by_cases hxi : x = i
    · subst hxi
      exact ⟨false, Sure.stack_left (o := Plain _ _) (so x hzi.symm) (so j hzj.symm) h hij fun l l' _ _ p p' c hc =>
        (List.mem_append.mp hc).elim (p c) (p' c)⟩
    by_cases hxj : x = j
    · subst hxj; exact ⟨false, Sure.stack_right (p := Plain _ _) h (by simp [Plain])⟩
    by_cases hxz : x = z
    · subst hxz; exact ⟨true, sz.stack_other h hxi hxj⟩
    · exact ⟨false, (so x hxz).stack_other h hxi hxj⟩
  | three b v w hL hw hb sw so hv =>
    have hd : Laid T b := Mono.laid (fun x => by
      by_cases hx : x = w
      · exact ⟨_, hx ▸ sw⟩
      · exact ⟨_, so x hx⟩) h
    by_cases hc : w = i ∨ w = j
    · obtain ⟨z, hz, hzi, hzj⟩ := exists_third hL i j
      have hzw : z ≠ w := fun e => by rcases hc with c | c <;> simp_all
      exact .split b v z (by omega) (by rwa [other z hzi hzj]) hb ((so z hzw).stack_other h hzi hzj) (hd.stack X h hij) hv
    · push Not at hc
      exact .split b v i (by omega) ni hb (Sure.stack_left (o := Plain _ _) (so i hc.1.symm) (so j hc.2.symm) h hij
        fun l l' _ _ p p' c hc => (List.mem_append.mp hc).elim (p c) (p' c)) (hd.stack X h hij) hv
  | two b hL hb hd => exact .laid i b (one hL).1 hb ((hd.laid h).stack X h hij)
  | split b v y hL hy hb sy hd hv => exact .laid i b (one hL).1 hb (hd.stack X h hij)
  | loose b v y hL hy hb sy hd hv hs =>
    obtain ⟨hw, hn⟩ := one hL
    rcases of_two hL hi hj hy hij with rfl | rfl
    · exact .whole y b v 0 (D y).length hw hb (Sure.stack_top (p := Plain b v) (o := Stretch _ _ _ _) sy h hij
        fun l l' e p => p.stretch_left e) hv hs (by omega) (.inl rfl)
    · exact .whole i b v (D i).length (D y).length hw hb (Sure.stack_bot (q := Plain b v) (o := Stretch _ _ _ _) sy h hij
        fun l l' e _ p => p.stretch_right e) hv hs (by omega) (.inr hn)
  | counts b hL hb hd =>
    by_cases h2 : live D = 2
    · obtain ⟨u, hu⟩ := hd i
      have hn := (one h2).2
      exact last (P := fun l => (l.take (D i).length).countP b = u) h2 (Sure.stack_top (p := fun l => l.countP b = u)
        (o := fun l => (l.take (D i).length).countP b = u) hu h hij fun l l' e p => by
          rw [List.take_left' e]; exact p) (many_counts hb li (by omega) u)
    · exact .counts b (by omega) hb (hd.stack X h hij)
  | rest b v y hL hy hb sy hv hs =>
    by_cases hyi : y = i
    · subst hyi
      exact .of_stretch h' big c4 (z := y) (p := 0) (s := (D y).length) (by omega) hb (Sure.stack_top (p := Plain b v) (o := Stretch b v _ _) sy h hij
        fun l l' e p => p.stretch_left e) hv hs (by omega) (by omega)
    by_cases hyj : y = j
    · subst hyj
      exact .of_stretch h' big c4 (z := i) (p := (D i).length) (s := (D y).length) (by omega) hb
        (Sure.stack_bot (q := Plain b v) (o := Stretch b v _ _) sy h hij fun l l' e _ p => p.stretch_right e) hv hs (by omega) (by omega)
    · obtain ⟨c, hc, e⟩ := hb (!v)
      refine .lacks y c (by omega) (by rwa [other y hyi hyj]) hc ((sy.stack_other h hyi hyj).imp h' fun S _ p hm => ?_)
      have := p c hm
      rw [e] at this; cases v <;> simp at this
  | lacks z c hL hz hc hN =>
    have hn := (one hL).2
    rcases of_two hL hi hj hz hij with rfl | rfl
    · exact last (P := fun l => ¬l[0]? = some c) hL (Sure.stack_top (p := fun l => c ∉ l) (o := fun l => ¬l[0]? = some c) hN h hij
        fun l l' e p q => p (List.mem_of_getElem? (by rwa [List.getElem?_append_left (by omega)] at q))) (many_place (n := n) (by omega) hc)
    · exact last (P := fun l => ¬l[(D i).length]? = some c) hL (Sure.stack_bot (q := fun l => c ∉ l)
        (o := fun l => ¬l[(D i).length]? = some c) hN h hij
        fun l l' e _ p q => p (List.mem_of_getElem? (by rwa [List.getElem?_append_right (by omega)] at q))) (many_place (n := n) (by omega) hc)
  | hole z g c hL hz hg hc hN =>
    have hn := (one hL).2
    rcases of_two hL hi hj (List.ne_nil_of_length_pos (by omega) : D z ≠ []) hij with rfl | rfl
    · exact last (P := fun l => ¬l[g]? = some c) hL (Sure.stack_top (p := fun l => ¬l[g]? = some c) (o := fun l => ¬l[g]? = some c)
        hN h hij fun l l' e p => by rwa [List.getElem?_append_left (by omega)]) (many_place (n := n) (by omega) hc)
    · exact last (P := fun l => ¬l[(D i).length + g]? = some c) hL (Sure.stack_bot (q := fun l => ¬l[g]? = some c)
        (o := fun l => ¬l[(D i).length + g]? = some c) hN h hij fun l l' e _ p => by
          rwa [List.getElem?_append_right (by omega), e, Nat.add_sub_cancel_left]) (many_place (n := n) (by omega) hc)
  | few z b v hL hN hz hn hs =>
    have hn' := (one hL).2
    rcases of_two hL hi hj (List.ne_nil_of_length_pos (by omega) : D z ≠ []) hij with rfl | rfl
    · exact last (P := fun l => ((l.drop 0).take (D z).length).countP (fun c => b c == v) ≤ 1) hL
        (Sure.stack_top (p := fun l => l.countP (fun c => b c == v) ≤ 1)
          (o := fun l => ((l.drop 0).take (D z).length).countP (fun c => b c == v) ≤ 1) hN h hij fun l l' e p => by
            rw [List.drop_zero, List.take_left' e]; exact p)
        (many_few (h := cap - 1) (f := (D z).length) (p := 0) (by omega) hn hs (by omega) (by omega))
    · exact last (P := fun l => ((l.drop (D i).length).take (D z).length).countP (fun c => b c == v) ≤ 1) hL
        (Sure.stack_bot (q := fun l => l.countP (fun c => b c == v) ≤ 1)
          (o := fun l => ((l.drop (D i).length).take (D z).length).countP (fun c => b c == v) ≤ 1) hN h hij fun l l' e e' p => by
            rw [List.drop_left' e, List.take_of_length_le e'.le]; exact p)
        (many_few (h := cap - 1) (f := (D z).length) (by omega) hn hs (by omega) (by omega))

end step

lemma stage₄ {as : Script ι} {r : ι} (H : Handled n r as T) (hcap : cap < n) (big : 2 * cap ≤ n + 1) (c4 : 4 ≤ cap)
    (h : as.Legal cap (newView n r)) (hk : as.total Action.cutCount (newView n r) ≤ 3) :
    Stage₄ n cap T (as.view (newView n r)) (as.total Action.cutCount (newView n r)) := by
  induction H with
  | new => exact .zero r rfl
  | step H a X ih =>
    rw [Script.legal_snoc] at h
    rw [Script.total_snoc] at hk ⊢
    rw [Script.view_snoc]
    have st := ih h.1 (by omega)
    cases a with
    | riffle i => exact st.riffle hcap (H.isLaw h.1) h.2
    | cut i j m => exact st.cut hcap big c4 (H.isLaw h.1) h.2 hk
    | stack i j => exact st.stack big c4 (H.isLaw h.1) h.2

/-- **Two full hands need four cuts**, whatever is done to the piles in hand. -/
theorem Script.Plays.four_cuts_by {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (H : Handled n r as T) (c4 : 4 ≤ cap)
    (big : 2 * cap ≤ n + 1) {ε : ℝ} (hε : lawTV n T r' ≤ ε) (small : ε < 1 / n) :
    4 ≤ as.total Action.cutCount (newView n r) := by
  have three := h.three_cuts_by H (by omega) (by omega) hε small
  by_contra hk
  have hw : Whole n (as.view (newView n r)) r' := ⟨h.length, h.ends⟩
  have hL : live (as.view (newView n r)) = 1 := by
    rw [live, sum_eq_single r' (fun x _ hx => by simp [h.ends x hx, alive]) (by simp), alive, h.length]; omega
  have st := stage₄ H (by omega) big c4 h.legal (by omega)
  rw [show as.total Action.cutCount (newView n r) = 3 by omega] at st
  cases st with
  | done r hr far =>
    obtain rfl := hr.eq (List.ne_nil_of_length_pos (by rw [h.length]; omega) : _ ≠ [])
    linarith
  | _ => omega

theorem Script.Plays.four_cuts {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (c4 : 4 ≤ cap)
    (big : 2 * cap ≤ n + 1) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (small : ε < 1 / n) :
    4 ≤ as.total Action.cutCount (newView n r) := h.four_cuts_by (handled_expect r as) c4 big hε small

end Shufflemath.HumanTime
