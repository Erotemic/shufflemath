module

public import Shufflemath.HumanTime.FewCuts
public import Shufflemath.HumanTime.Passes

@[expose] public section

/-!
# A fastest plan exists

`exists_plan`: two slots and a hand of two cards are enough to bring any deck as close to uniform
as one likes.  The plan is slow: riffle the top two cards, move the top card to the bottom, repeat.
`exists_fastest`: hence, if every action costs at least some `δ > 0`, the least time is attained, for every deck,
hand, threshold and profile.  Only finitely many scripts are as short as the slow plan allows.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

/-! ### Two moves at random on a finite set -/

section moves

variable {X : Type*} {D : Finset X} {φ ψ : X → X}

/-- Go to `φ x` with probability 3/4, to `ψ x` with probability 1/4. -/
noncomputable def stir (φ ψ : X → X) (f : X → ℝ) (x : X) : ℝ := 3 / 4 * f (φ x) + 1 / 4 * f (ψ x)

/-- `y` can be reached from `x` in `k` moves. -/
inductive Path (φ ψ : X → X) : ℕ → X → X → Prop
  | nil (x) : Path φ ψ 0 x x
  | left {k x y} : Path φ ψ k (φ x) y → Path φ ψ (k + 1) x y
  | right {k x y} : Path φ ψ k (ψ x) y → Path φ ψ (k + 1) x y

lemma Path.trans {j k : ℕ} {x y z : X} (h : Path φ ψ j x y) (h' : Path φ ψ k y z) : Path φ ψ (j + k) x z := by
  induction h with
  | nil => simpa using h'
  | left _ ih => rw [Nat.add_right_comm]; exact .left (ih h')
  | right _ ih => rw [Nat.add_right_comm]; exact .right (ih h')

lemma stir_sum (hφ : Set.MapsTo φ D D) (hψ : Set.MapsTo ψ D D) (iφ : Set.InjOn φ D) (iψ : Set.InjOn ψ D)
    (f : X → ℝ) : ∑ x ∈ D, stir φ ψ f x = ∑ x ∈ D, f x := by
  have key : ∀ θ : X → X, Set.MapsTo θ D D → Set.InjOn θ D → ∑ x ∈ D, f (θ x) = ∑ x ∈ D, f x :=
    fun θ m i => sum_nbij θ m i (surjOn_of_injOn_of_card_le θ m i le_rfl) fun _ _ => rfl
  simp only [stir, sum_add_distrib, ← mul_sum, key φ hφ iφ, key ψ hψ iψ]
  ring

lemma stir_iter_sum (hφ : Set.MapsTo φ D D) (hψ : Set.MapsTo ψ D D) (iφ : Set.InjOn φ D) (iψ : Set.InjOn ψ D)
    (f : X → ℝ) (k : ℕ) : ∑ x ∈ D, (stir φ ψ)^[k] f x = ∑ x ∈ D, f x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', stir_sum hφ hψ iφ iψ, ih]

lemma stir_iter_le (hφ : Set.MapsTo φ D D) (hψ : Set.MapsTo ψ D D) {f : X → ℝ} {a : ℝ}
    (h : ∀ x ∈ D, f x ≤ a) (k : ℕ) : ∀ x ∈ D, (stir φ ψ)^[k] f x ≤ a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x hx
    rw [iterate_succ_apply', stir]
    linarith [ih _ (hφ hx), ih _ (hψ hx)]

lemma Path.le_stir (hφ : Set.MapsTo φ D D) (hψ : Set.MapsTo ψ D D) {f : X → ℝ} {b : ℝ}
    (h : ∀ x ∈ D, b ≤ f x) {k : ℕ} {x y : X} (p : Path φ ψ k x y) (hx : x ∈ D) :
    b + (1 / 4) ^ k * (f y - b) ≤ (stir φ ψ)^[k] f x := by
  have low : ∀ (k : ℕ), ∀ x ∈ D, b ≤ (stir φ ψ)^[k] f x := fun k => by
    induction k with
    | zero => exact h
    | succ k ih =>
      intro x hx
      rw [iterate_succ_apply', stir]
      linarith [ih _ (hφ hx), ih _ (hψ hx)]
  induction p with
  | nil x => simp
  | @left k x y _ ih =>
    rw [iterate_succ_apply', stir, pow_succ]
    linarith [ih (hφ hx), low k _ (hφ hx), low k _ (hψ hx)]
  | @right k x y _ ih =>
    rw [iterate_succ_apply', stir, pow_succ]
    linarith [ih (hψ hx), low k _ (hφ hx), low k _ (hψ hx)]

/-- If `K` moves can lead from anywhere to anywhere, the chain forgets where it started. -/
lemma stir_near (hφ : Set.MapsTo φ D D) (hψ : Set.MapsTo ψ D D) (iφ : Set.InjOn φ D) (iψ : Set.InjOn ψ D)
    (ne : D.Nonempty) {K : ℕ} (hK : ∀ x ∈ D, ∀ y ∈ D, Path φ ψ K x y) {f : X → ℝ}
    (hf : ∀ x ∈ D, 0 ≤ f x ∧ f x ≤ 1) (m : ℕ) {x : X} (hx : x ∈ D) :
    |(stir φ ψ)^[K * m] f x - (∑ y ∈ D, f y) / #D| ≤ (1 - (1 / 4) ^ K) ^ m := by
  have osc : ∀ m : ℕ, ∀ x ∈ D, ∀ y ∈ D,
      (stir φ ψ)^[K * m] f x - (stir φ ψ)^[K * m] f y ≤ (1 - (1 / 4) ^ K) ^ m := by
    intro m
    induction m with
    | zero => intro x hx y hy; simp; linarith [(hf x hx).2, (hf y hy).1]
    | succ m ih =>
      intro x hx y hy
      obtain ⟨u, hu, top⟩ := exists_max_image D ((stir φ ψ)^[K * m] f) ne
      obtain ⟨v, hv, bot⟩ := exists_min_image D ((stir φ ψ)^[K * m] f) ne
      rw [show K * (m + 1) = K + K * m by ring, iterate_add_apply, pow_succ]
      have h1 := stir_iter_le hφ hψ top K x hx
      have h2 := (hK y hy u hu).le_stir hφ hψ bot hy
      have h3 := mul_le_mul_of_nonneg_right (ih u hu v hv)
        (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num) : (1 / 4 : ℝ) ^ K ≤ 1))
      linarith
  have hD : (0 : ℝ) < #D := by exact_mod_cast ne.card_pos
  rw [← stir_iter_sum hφ hψ iφ iψ f (K * m), abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ hD, mul_comm _ (#D : ℝ), ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => by linarith [osc m y hy x hx]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hD, mul_comm _ (#D : ℝ), ← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun y hy => by linarith [osc m x hx y hy]

end moves

/-! ### The slow plan -/

/-- Exchange the top two cards. -/
def flip2 : List ℕ → List ℕ
  | x :: y :: t => y :: x :: t
  | l => l

lemma flip2_flip2 (l : List ℕ) : flip2 (flip2 l) = l := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rfl

lemma flip2_perm (l : List ℕ) : (flip2 l).Perm l := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · exact .refl _
  · exact .refl _
  · exact .swap _ _ _

/-- The top card goes to the bottom; or the second one does. -/
abbrev down (l : List ℕ) : List ℕ := l.rotate 1
abbrev down2 (l : List ℕ) : List ℕ := (flip2 l).rotate 1

lemma path_rotate (u w : List ℕ) : Path down down2 u.length (u ++ w) (w ++ u) := by
  induction u generalizing w with
  | nil => simpa using Path.nil w
  | cons a u ih =>
    refine .left ?_
    have := ih (w ++ [a])
    simpa [down, List.rotate_cons_succ] using this

/-- One turn of the deck can exchange any two neighbours, or nothing. -/
lemma path_swap (u v : List ℕ) (x y : ℕ) :
    Path down down2 (u.length + v.length + 2) (u ++ x :: y :: v) (u ++ y :: x :: v) := by
  have h1 := path_rotate u (x :: y :: v)
  have h2 : Path down down2 1 (x :: y :: v ++ u) (x :: v ++ u ++ [y]) :=
    .right (by simpa [down2, flip2, List.rotate_cons_succ] using Path.nil _)
  have h3 := path_rotate (x :: v) (u ++ [y])
  have := h1.trans (h2.trans (by simpa using h3))
  rw [show u.length + v.length + 2 = u.length + (1 + (x :: v).length) by simp; ring]
  simpa using this

lemma path_turns (l : List ℕ) (k : ℕ) : Path down down2 (l.length * k) l l := by
  induction k with
  | zero => exact .nil l
  | succ k ih => exact ih.trans (by simpa using path_rotate l [])

lemma path_perm {l l' : List ℕ} (h : l.Perm l') : ∃ k, Path down down2 (l.length * k) l l' := by
  suffices ∀ u : List ℕ, ∃ k, Path down down2 ((u ++ l).length * k) (u ++ l) (u ++ l') by simpa using this []
  induction h with
  | nil => exact fun u => ⟨0, by simpa using Path.nil _⟩
  | cons x _ ih => intro u; simpa using ih (u ++ [x])
  | swap x y t =>
    intro u
    refine ⟨1, ?_⟩
    have := path_swap u t y x
    rwa [show u.length + t.length + 2 = (u ++ y :: x :: t).length * 1 by simp; ring] at this
  | trans h _ ih ih' =>
    intro u
    obtain ⟨j, hj⟩ := ih u
    obtain ⟨k, hk⟩ := ih' u
    refine ⟨j + k, ?_⟩
    rw [mul_add]
    refine hj.trans ?_
    rwa [List.length_append, h.length_eq, ← List.length_append]

/-- All orders of the deck. -/
def decks (n : ℕ) : Finset (List ℕ) := (univ : Finset (Equiv.Perm (Fin n))).image deck

lemma mem_decks {n : ℕ} {l : List ℕ} : l ∈ decks n ↔ l.Perm (List.range n) := by
  constructor
  · intro h
    obtain ⟨σ, -, rfl⟩ := mem_image.mp h
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun c => ?_
    · exact List.nodup_ofFn.mpr (Fin.val_injective.comp σ.injective)
    · simp only [deck, List.mem_ofFn, List.mem_range]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ (σ k).isLt, fun hc => ⟨σ.symm ⟨c, hc⟩, by simp⟩⟩
  · intro h
    have len : l.length = n := by simpa using h.length_eq
    have lt : ∀ k : Fin n, l[k]'(by rw [len]; exact k.isLt) < n := fun k =>
      List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))
    have inj : Injective fun k : Fin n => (⟨l[k]'(by rw [len]; exact k.isLt), lt k⟩ : Fin n) := by
      intro a b e
      have nd : l.Nodup := h.nodup_iff.mpr List.nodup_range
      have := (nd.getElem_inj_iff).mp (Fin.mk.inj e)
      exact Fin.ext this
    refine mem_image.mpr ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), mem_univ _, ?_⟩
    refine List.ext_getElem (by simp [deck, len]) fun k h1 h2 => ?_
    simp [deck]

lemma card_decks (n : ℕ) : #(decks n) = n.factorial := by
  rw [decks, card_image_of_injective _ deck_injective, card_univ, Fintype.card_perm, Fintype.card_fin]

section slow

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

/-- From slot `a` to slot `b`: riffle the top two cards, move the top card to the bottom. -/
def beat (a b : ι) : Script ι := [.cut a b 2, .riffle a, .stack a b, .cut a b 1, .stack b a]

lemma onePile_ext {α : Type*} {S : ι → List α} {r : ι} {l : List α} (h : S r = l)
    (h' : ∀ i ≠ r, S i = []) : S = onePile r l := by
  funext i
  by_cases c : i = r
  · subst c; rw [h, onePile_same]
  · rw [h' i c, onePile_other c]

/-- Taking the top `k` cards away and putting them back. -/
lemma doStack_doCut {α : Type*} {a b : ι} (hab : a ≠ b) (k : ℕ) (l : List α) :
    doStack a b (doCut a b k (onePile a l)) = onePile a l := by
  refine onePile_ext ?_ fun i hi => ?_
  · rw [doStack_left hab, doCut_left, doCut_right hab, onePile_same, List.take_append_drop]
  · by_cases hb : i = b
    · subst hb; exact doStack_right
    · rw [doStack_other hi hb, doCut_other hi hb, onePile_other hi]

lemma doStack_doCut' {α : Type*} {a b : ι} (hab : a ≠ b) (k : ℕ) (l : List α) :
    doStack b a (doCut a b k (onePile a l)) = onePile b (l.drop k ++ l.take k) := by
  refine onePile_ext ?_ fun i hi => ?_
  · rw [doStack_left hab.symm, doCut_left, doCut_right hab, onePile_same]
  · by_cases ha : i = a
    · subst ha; exact doStack_right
    · rw [doStack_other hi ha, doCut_other ha hi, onePile_other ha]

lemma coin_two (F : List Bool → ℝ) : coin 2 F =
    (F [false, false] + F [false, true] + F [true, false] + F [true, true]) / 4 := by
  simp only [coin]; ring

lemma beat_expect {a b : ι} (hab : a ≠ b) (F : (ι → List ℕ) → ℝ) {l : List ℕ} (hl : 2 ≤ l.length) :
    (beat a b).expect F (onePile a l) = stir down down2 (fun l => F (onePile b l)) l := by
  obtain ⟨x, y, t, rfl⟩ : ∃ x y t, l = x :: y :: t := by
    rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp at hl ⊢
  have top : doCut a b 2 (onePile a (x :: y :: t)) a = [x, y] := by simp [onePile_same]
  have put : ∀ u : List ℕ, doStack a b (update (doCut a b 2 (onePile a (x :: y :: t))) a u) =
      onePile a (u ++ t) := fun u => by
    refine onePile_ext ?_ fun i hi => ?_
    · rw [doStack_left hab, update_self, update_of_ne hab.symm, doCut_right hab, onePile_same]; rfl
    · by_cases hb : i = b
      · subst hb; exact doStack_right
      · rw [doStack_other hi hb, update_of_ne hi, doCut_other hi hb, onePile_other hi]
  simp only [beat, Script.expect, Action.expect, top, put, doStack_doCut' hab, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, coin_two]
  simp [stir, down, down2, flip2, riffle, merge, List.rotate_cons_succ]
  ring

lemma beat_legal {a b : ι} (hab : a ≠ b) (hcap : 2 ≤ cap) {l : List (Option ℕ)} (hl : 3 ≤ l.length) :
    Script.Legal cap (beat a b) (onePile a l) ∧
      ∃ l', l'.length = l.length ∧ Script.view (beat a b) (onePile a l) = onePile b l' := by
  have put : ∀ u : List (Option ℕ), doStack a b (update (doCut a b 2 (onePile a l)) a u) =
      onePile a (u ++ l.drop 2) := fun u => by
    refine onePile_ext ?_ fun i hi => ?_
    · rw [doStack_left hab, update_self, update_of_ne hab.symm, doCut_right hab, onePile_same]
    · by_cases hb : i = b
      · subst hb; exact doStack_right
      · rw [doStack_other hi hb, update_of_ne hi, doCut_other hi hb, onePile_other hi]
  have ha : ((l.take 2).length) = 2 := by simp; omega
  have hd : l.drop 2 ≠ [] := by simp; omega
  refine ⟨?_, ?_⟩
  · simp only [beat, Script.Legal, Action.Legal, Action.view, put, doCut_left, doCut_right hab, onePile_same,
      update_self, update_of_ne hab.symm, onePile_other hab.symm, ha, List.length_append,
      List.length_replicate, List.length_drop, and_true, true_and]
    refine ⟨⟨hab, by omega, by omega⟩, ⟨le_rfl, hcap⟩, ⟨hab, by simp, hd⟩, ⟨hab, by omega, by omega⟩, hab.symm, ?_, ?_⟩
    · rw [← List.length_pos_iff]; simp
    · rw [← List.length_pos_iff]; simp
  · refine ⟨_, ?_, by simp only [beat, Script.view, Action.view, put, doStack_doCut' hab]; rfl⟩
    simp [onePile_same]; omega

lemma Script.legal_append (as bs : Script ι) (D : ι → List (Option ℕ)) :
    Script.Legal cap (as ++ bs) D ↔ Script.Legal cap as D ∧ Script.Legal cap bs (Script.view as D) := by
  induction as generalizing D with
  | nil => simp [Script.Legal, Script.view]
  | cons a as ih => simp [Script.Legal, Script.view, ih, and_assoc]

lemma Script.view_append (as bs : Script ι) (D : ι → List (Option ℕ)) :
    Script.view (as ++ bs) D = Script.view bs (Script.view as D) := by
  induction as generalizing D with
  | nil => rfl
  | cons a as ih => simp [Script.view, ih]

/-- `m` times there and back. -/
def slow (a b : ι) : ℕ → Script ι
  | 0 => []
  | m + 1 => beat a b ++ (beat b a ++ slow a b m)

lemma down_length (l : List ℕ) : (down l).length = l.length := List.length_rotate _ _
lemma down2_length (l : List ℕ) : (down2 l).length = l.length := by
  rw [down2, List.length_rotate, (flip2_perm l).length_eq]

lemma slow_expect {a b : ι} (hab : a ≠ b) (F : (ι → List ℕ) → ℝ) (m : ℕ) {l : List ℕ} (hl : 2 ≤ l.length) :
    (slow a b m).expect F (onePile a l) = (stir down down2)^[2 * m] (fun l => F (onePile a l)) l := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    rw [slow, Script.expect_append, beat_expect hab _ hl, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
      iterate_succ_apply', stir, stir, Script.expect_append]
    have : ∀ l : List ℕ, 2 ≤ l.length → (beat b a).expect ((slow a b m).expect F) (onePile b l) =
        (stir down down2)^[2 * m + 1] (fun l => F (onePile a l)) l := fun l hl => by
      rw [beat_expect hab.symm _ hl, iterate_succ_apply', stir, stir, ih (by rwa [down_length]),
        ih (by rwa [down2_length])]
    rw [this _ (by rwa [down_length]), this _ (by rwa [down2_length])]

lemma slow_legal {a b : ι} (hab : a ≠ b) (hcap : 2 ≤ cap) (m : ℕ) {l : List (Option ℕ)} (hl : 3 ≤ l.length) :
    Script.Legal cap (slow a b m) (onePile a l) ∧
      ∃ l', l'.length = l.length ∧ Script.view (slow a b m) (onePile a l) = onePile a l' := by
  induction m generalizing l with
  | zero => exact ⟨trivial, l, rfl, rfl⟩
  | succ m ih =>
    obtain ⟨h1, l1, e1, v1⟩ := beat_legal hab hcap hl
    obtain ⟨h2, l2, e2, v2⟩ := beat_legal hab.symm hcap (l := l1) (by omega)
    obtain ⟨h3, l3, e3, v3⟩ := ih (l := l2) (by omega)
    simp only [slow, Script.legal_append, Script.view_append, v1, v2, v3]
    exact ⟨⟨h1, h2, h3⟩, l3, by omega, rfl⟩

/-- Scripts that act on the deck as two moves at random get as close as one likes. -/
lemma exists_near {φ ψ : List ℕ → List ℕ} (hφ : ∀ l, (φ l).Perm l) (hψ : ∀ l, (ψ l).Perm l)
    (iφ : Injective φ) (iψ : Injective ψ) (r : ι) {K : ℕ}
    (hK : ∀ x ∈ decks n, ∀ y ∈ decks n, Path φ ψ K x y) (as : ℕ → Script ι)
    (has : ∀ m F, (as m).expect F (newDeck n r) = (stir φ ψ)^[K * m] (fun l => F (onePile r l)) (List.range n))
    {ε : ℝ} (hε : 0 < ε) : ∃ m, (as m).tv n r r ≤ ε := by
  classical
  have mφ : Set.MapsTo φ (decks n) (decks n) := fun l hl => mem_decks.mpr ((hφ l).trans (mem_decks.mp hl))
  have mψ : Set.MapsTo ψ (decks n) (decks n) := fun l hl => mem_decks.mpr ((hψ l).trans (mem_decks.mp hl))
  have hf : (0 : ℝ) < n.factorial := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hε hf)
    (show 1 - (1 / 4 : ℝ) ^ K < 1 by linarith [show (0 : ℝ) < (1 / 4) ^ K by positivity])
  refine ⟨m, ?_⟩
  have each : ∀ σ : Equiv.Perm (Fin n), |(as m).prob r r σ - 1 / n.factorial| ≤ ε / n.factorial := by
    intro σ
    have start : List.range n ∈ decks n := mem_decks.mpr (.refl _)
    have key := stir_near mφ mψ iφ.injOn iψ.injOn ⟨_, start⟩ hK
      (f := fun l => if onePile r l = onePile r (deck σ) then (1 : ℝ) else 0)
      (fun l _ => by split <;> norm_num) m start
    have one : ∑ l ∈ decks n, (if onePile r l = onePile r (deck σ) then (1 : ℝ) else 0) = 1 := by
      rw [sum_eq_single (deck σ)]
      · simp
      · intro l _ hl
        exact ite_eq_right fun e => hl (by simpa [onePile_same] using congrFun e r)
      · exact fun c => absurd (mem_image_of_mem _ (mem_univ σ)) c
    rw [one, card_decks] at key
    have e : (as m).prob r r σ = (stir φ ψ)^[K * m]
        (fun l => if onePile r l = onePile r (deck σ) then (1 : ℝ) else 0) (List.range n) := by
      rw [Script.prob, has]; congr!
    rw [e]; exact key.trans hm.le
  rw [Script.tv]
  have := sum_le_card_nsmul univ _ _ fun σ _ => each σ
  rw [card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hf.ne'] at this
  linarith

/-- **Every deck can be shuffled**, as well as one likes, with two slots and two cards in hand. -/
theorem exists_plan [Nontrivial ι] (n : ℕ) (hcap : 2 ≤ cap) (r : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ as : Script ι, as.Plays cap n r r ∧ as.tv n r r ≤ ε := by
  classical
  obtain ⟨b, hb⟩ := exists_ne r
  rcases Nat.lt_or_ge n 3 with small | big
  · -- riffle the whole deck, or do nothing
    have legal : ∀ (m : ℕ) (l : List (Option ℕ)), l.length = 2 →
        Script.Legal cap (List.replicate m (.riffle r)) (onePile r l) ∧
          ∀ i ≠ r, Script.view (List.replicate m (.riffle r)) (onePile r l) i = [] := by
      intro m
      induction m with
      | zero => exact fun l _ => ⟨trivial, fun i hi => onePile_other hi _⟩
      | succ m ih =>
        intro l hl
        have e : (Action.riffle r).view (onePile r l) = onePile r (List.replicate 2 none) :=
          onePile_ext (by simp [Action.view, onePile_same, hl]) fun i hi => by
            simp [Action.view, hi, onePile_other hi]
        have := ih (List.replicate 2 none) (by simp)
        simp only [List.replicate_succ, Script.Legal, Script.view, e]
        exact ⟨⟨⟨by simp [onePile_same, hl], by simp [onePile_same, hl, hcap]⟩, this.1⟩, this.2⟩
    rcases Nat.lt_or_ge n 2 with tiny | two
    · refine ⟨[], ⟨trivial, fun i hi => onePile_other hi _⟩, ?_⟩
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (by omega)
      have e : ∀ σ : Equiv.Perm (Fin n), Script.prob ([] : Script ι) r r σ = 1 := fun σ => by
        have : deck σ = List.range n := List.ext_getElem (by simp [deck]) fun k h1 h2 => by
          have h3 : k < n := by simpa using h2
          have := congrArg Fin.val (Subsingleton.elim (σ ⟨k, h3⟩) ⟨k, h3⟩)
          simpa [deck] using this
        rw [Script.prob, Script.expect, this, ite_eq_left rfl]
      have f1 : n.factorial = 1 := by interval_cases n <;> rfl
      rw [Script.tv]
      simp only [e, f1]
      simpa using hε.le
    · obtain rfl : n = 2 := by omega
      have step : ∀ (F : (ι → List ℕ) → ℝ) (l : List ℕ), l.length = 2 →
          (Action.riffle r).expect F (onePile r l) = stir id flip2 (fun l => F (onePile r l)) l := by
        intro F l hl
        obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
        have e : ∀ u : List ℕ, update (onePile r [x, y]) r u = onePile r u := fun u => by simp [onePile]
        simp only [Action.expect, onePile_same, e, List.length_cons, List.length_nil, Nat.zero_add,
          Nat.reduceAdd, coin_two]
        simp [stir, flip2, riffle, merge]
        ring
      have run : ∀ (m : ℕ) (F : (ι → List ℕ) → ℝ) (l : List ℕ), l.length = 2 →
          Script.expect (List.replicate m (.riffle r)) F (onePile r l) =
            (stir id flip2)^[1 * m] (fun l => F (onePile r l)) l := by
        intro m F
        rw [one_mul]
        induction m with
        | zero => exact fun _ _ => rfl
        | succ m ih =>
          intro l hl
          rw [List.replicate_succ, Script.expect, step _ l hl, iterate_succ_apply', stir, stir,
            id, ih _ hl, ih _ ((flip2_perm l).length_eq.trans hl)]
      obtain ⟨m, hm⟩ := exists_near (n := 2) (φ := id) (ψ := flip2) (fun _ => .refl _) flip2_perm injective_id
        (Function.LeftInverse.injective flip2_flip2) r (K := 1) (fun x hx y hy => by
          obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp
            (show x.length = 2 by simpa using (mem_decks.mp hx).length_eq)
          obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp
            (show y.length = 2 by simpa using (mem_decks.mp hy).length_eq)
          have p := (mem_decks.mp hy).trans (mem_decks.mp hx).symm
          rcases List.perm_pair.mp p with e | e
          · rw [e]; exact .left (.nil _)
          · rw [e]; exact .right (.nil _))
        (fun m => List.replicate m (.riffle r)) (fun m F => run m F _ (by simp)) hε
      exact ⟨_, ⟨(legal m _ (by simp)).1, (legal m _ (by simp)).2⟩, hm⟩
  · -- turn the deck over and over
    have reach : ∀ x ∈ decks n, ∀ y ∈ decks n, ∃ k, Path down down2 (n * k) x y := fun x hx y hy => by
      have := path_perm ((mem_decks.mp hx).trans (mem_decks.mp hy).symm)
      rwa [show x.length = n by simpa using (mem_decks.mp hx).length_eq] at this
    choose! k hk using reach
    set B := ∑ x ∈ decks n, ∑ y ∈ decks n, k x y
    have hK : ∀ x ∈ decks n, ∀ y ∈ decks n, Path down down2 (2 * (n * B)) x y := fun x hx y hy => by
      have le : k x y ≤ B := (single_le_sum (f := k x) (fun _ _ => Nat.zero_le _) hy).trans
        (single_le_sum (f := fun x => ∑ y ∈ decks n, k x y) (fun _ _ => Nat.zero_le _) hx)
      have loop := path_turns y (2 * B - k x y)
      rw [show y.length = n by simpa using (mem_decks.mp hy).length_eq] at loop
      have := (hk x hx y hy).trans loop
      rwa [← mul_add, show k x y + (2 * B - k x y) = 2 * B by omega, ← mul_assoc, mul_comm n 2, mul_assoc] at this
    obtain ⟨m, hm⟩ := exists_near (fun l => List.rotate_perm l 1)
      (fun l => (List.rotate_perm _ 1).trans (flip2_perm l)) (List.rotate_injective 1)
      ((List.rotate_injective 1).comp (Function.LeftInverse.injective flip2_flip2)) r hK
      (fun m => slow r b (n * B * m))
      (fun m F => by rw [slow_expect hb.symm F _ (by simp; omega), mul_assoc 2]) hε
    obtain ⟨h1, l, -, h2⟩ := slow_legal hb.symm hcap (n * B * m) (l := (List.range n).map some) (by simpa using big)
    exact ⟨_, ⟨h1, fun i hi => by rw [h2]; exact onePile_other hi _⟩, hm⟩

/-! ### The fastest plan -/

lemma Fits.le {S : ι → List ℕ} {D : ι → List (Option ℕ)} (h : Fits n S D) (i : ι) : (D i).length ≤ n := by
  rw [← h.length i]
  have := Multiset.card_le_card (single_le_sum
    (f := fun i => (S i : Multiset ℕ)) (fun _ _ => Multiset.zero_le _) (mem_univ i))
  rw [h.cards] at this
  simpa using this

/-- Actions on `n` cards. -/
def moves (ι : Type*) (n : ℕ) : Set (Action ι) :=
  {a | match a with | .cut _ _ k => k < n | _ => True}

lemma moves_finite (n : ℕ) : (moves ι n).Finite := by
  refine (Set.finite_range (Sum.elim (fun i : ι => Action.riffle i) (Sum.elim
    (fun x : ι × ι × Fin n => .cut x.1 x.2.1 x.2.2) fun x : ι × ι => .stack x.1 x.2))).subset fun a ha => ?_
  cases a with
  | riffle i => exact ⟨.inl i, rfl⟩
  | cut i j k => exact ⟨.inr (.inl (i, j, ⟨k, ha⟩)), rfl⟩
  | stack i j => exact ⟨.inr (.inr (i, j)), rfl⟩

lemma legal_moves {as : Script ι} {r : ι} (h : as.Legal cap (newView n r)) : ∀ a ∈ as, a ∈ moves ι n := by
  induction as using List.reverseRecOn with
  | nil => simp
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih h.1 x hx
    · obtain rfl := List.mem_singleton.mp hx
      obtain ⟨S, hS⟩ := (isLaw h.1).exists
      cases x with
      | cut i j k => exact h.2.2.2.2.trans_le (hS.le i)
      | _ => trivial

lemma scripts_finite (n B : ℕ) : {as : Script ι | as.length ≤ B ∧ ∀ a ∈ as, a ∈ moves ι n}.Finite := by
  have : Finite (moves ι n) := moves_finite n
  refine ((List.finite_length_le (moves ι n) B).image (List.map Subtype.val)).subset fun as h => ?_
  exact ⟨as.attach.map fun a => ⟨a.1, h.2 _ a.2⟩, by simpa using h.1, by simp [Function.comp_def]⟩

variable [LT ι] [DecidableLT ι]

/-- Every action costs at least `δ`. -/
structure Profile.AtLeast (P : Profile) (δ : ℚ) : Prop where
  riffle : ∀ s, δ ≤ P.riffle s
  cut : ∀ s k, δ ≤ P.cut s k
  stack : ∀ a b, δ ≤ P.stack a b
  move : ∀ s, 0 ≤ P.move s

lemma Profile.AtLeast.time {P : Profile} {δ : ℚ} (h : P.AtLeast δ) (as : Script ι) (D : ι → List (Option ℕ)) :
    δ * as.length ≤ as.total (Action.price P) D := by
  induction as generalizing D with
  | nil => simp [Script.total]
  | cons a as ih =>
    have := ih (a.view D)
    have carry : ∀ (p : Prop) [Decidable p] s, 0 ≤ if p then P.move s else 0 := fun p _ s => by
      split_ifs <;> [exact h.move s; exact le_rfl]
    rw [Script.total, List.length_cons]
    push_cast
    suffices δ ≤ a.price P D by linarith
    cases a with
    | riffle i => exact h.riffle _
    | cut i j k => exact le_add_of_le_of_nonneg (h.cut _ _) (carry _ _)
    | stack i j => exact le_add_of_le_of_nonneg (h.stack _ _) (carry _ _)

/-- **A fastest plan exists**, for every deck, hand of at least two cards, threshold and prices. -/
theorem exists_fastest [Nontrivial ι] (n : ℕ) (hcap : 2 ≤ cap) (r : ι) {ε : ℝ} (hε : 0 < ε) {P : Profile} {δ : ℚ}
    (hδ : 0 < δ) (hP : P.AtLeast δ) :
    ∃ (as : Script ι) (r' : ι), as.Plays cap n r r' ∧ as.tv n r r' ≤ ε ∧
      ∀ (bs : Script ι) (s : ι), bs.Plays cap n r s → bs.tv n r s ≤ ε → as.time P n r ≤ bs.time P n r := by
  obtain ⟨as₀, h₀, t₀⟩ := exists_plan (cap := cap) n hcap r hε
  set good : Set (Script ι) := {as | (∃ r', as.Plays cap n r r' ∧ as.tv n r r' ≤ ε) ∧ as.time P n r ≤ as₀.time P n r}
  have fin : good.Finite := by
    refine (scripts_finite n ⌊as₀.time P n r / δ⌋₊).subset fun as h => ⟨?_, ?_⟩
    · refine Nat.le_floor ((le_div_iff₀' hδ).mpr ((hP.time as (newView n r)).trans h.2))
    · obtain ⟨⟨r', h1, -⟩, -⟩ := h
      exact legal_moves h1.legal
  obtain ⟨as, ⟨⟨r', h1, h2⟩, h3⟩, least⟩ := Set.exists_min_image good (fun as => as.time P n r) fin
    ⟨as₀, ⟨r, h₀, t₀⟩, le_rfl⟩
  refine ⟨as, r', h1, h2, fun bs s hb tb => ?_⟩
  rcases le_total (bs.time P n r) (as₀.time P n r) with c | c
  · exact least bs ⟨⟨s, hb, tb⟩, c⟩
  · exact h3.trans c

end slow

end Shufflemath.HumanTime
