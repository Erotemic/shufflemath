module

public import Shufflemath.HumanTime.LowerBound
public import Shufflemath.HumanTime.Entropy

@[expose] public section

/-!
# How many cuts it takes to spread the cards

Label every position by the last riffle its pile took part in.  Averaged over equal
labels, the positions of single cards have an entropy that cuts and stacks do not
change and that a riffle of `x` raises by at most the entropy of the labels in `x`:
`M log 2` for every place where the labels change, and only stacks make such places.
Hence (`Script.Plays.mixing`), with `S` stacks and piles of at most `M` cards,

  `n log n + (n / M - 1) M log 2 ≤ n log M + S M log 2 + (1 + n ε) log (1 + n ε)`.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function Finset

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n M : ℕ}
  {T : ((ι → List ℕ) → ℝ) → ℝ} {D : ι → List (Option ℕ)}

/-! ### Counting labelled cards -/

lemma count_zip_replicate {s : List ℕ} {m : ℕ} (h : s.length = m) (c : ℕ) (b l : Label) :
    (s.zip (List.replicate m b)).count (c, l) = if l = b then s.count c else 0 := by
  subst h
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.length_cons, List.replicate_succ, List.zip_cons_cons, List.count_cons, ih,
      beq_iff_eq, Prod.mk.injEq]
    by_cases e : l = b
    · subst e; simp [eq_comm]
    · simp [e, Ne.symm e]

lemma sum_count_zip_label {s : List ℕ} {x : List Label} (h : s.length = x.length) {A : Finset Label}
    (hA : ∀ l ∈ x, l ∈ A) (c : ℕ) : ∑ l ∈ A, (s.zip x).count (c, l) = s.count c := by
  induction s generalizing x with
  | nil => simp
  | cons a s ih =>
    obtain _ | ⟨b, x⟩ := x
    · simp at h
    have hb := hA b (by simp)
    simp only [List.zip_cons_cons, List.count_cons, sum_add_distrib,
      ih (by simpa using h) fun l hl => hA l (by simp [hl])]
    congr 1
    by_cases e : a = c <;> simp [e, hb]

lemma sum_count_zip_card {s : List ℕ} {x : List Label} (h : s.length = x.length)
    (hs : ∀ c ∈ s, c < n) (l : Label) :
    ∑ c ∈ range n, (s.zip x).count (c, l) = x.count l := by
  induction s generalizing x with
  | nil => simp [List.length_eq_zero_iff.mp h.symm]
  | cons a s ih =>
    obtain _ | ⟨b, x⟩ := x
    · simp at h
    have ha := hs a (by simp)
    simp only [List.zip_cons_cons, List.count_cons, sum_add_distrib,
      ih (by simpa using h) fun c hc => hs c (by simp [hc])]
    congr 1
    by_cases e : b = l <;> simp [e, ha]

/-- Expected number of cards `c` on label `l` in pile `i`, labelled by `x`. -/
noncomputable def part (T : ((ι → List ℕ) → ℝ) → ℝ) (i : ι) (x : List Label) (l : Label) (c : ℕ) :
    ℝ := T fun S => ((S i).zip x).count (c, l)

noncomputable def mass (T : ((ι → List ℕ) → ℝ) → ℝ) (L : ι → List Label) (l : Label) (c : ℕ) :
    ℝ := ∑ i, part T i (L i) l c

variable {L : ι → List Label} {A : Finset Label}

lemma part_nonneg (h : IsLaw n T D) (i : ι) (x : List Label) (l : Label) (c : ℕ) :
    0 ≤ part T i x l c := by
  rw [← h.zero]; exact h.mono _ _ fun S _ => by positivity

lemma part_nil (h : IsLaw n T D) (i : ι) (l : Label) (c : ℕ) : part T i [] l c = 0 := by
  simpa [part] using h.zero

lemma Fits.lt {S : ι → List ℕ} (h : Fits n S D) (i : ι) : ∀ c ∈ S i, c < n := fun c hc => by
  have : c ∈ ∑ i, (S i : Multiset ℕ) := Multiset.mem_sum.mpr ⟨i, mem_univ i, by simpa using hc⟩
  rw [h.cards] at this
  simpa using this

lemma sum_part (h : IsLaw n T D) {i : ι} {x : List Label} (hx : x.length = (D i).length)
    (l : Label) : ∑ c ∈ range n, part T i x l c = x.count l := by
  simp only [part, ← h.sum]
  rw [h.congr (g := fun _ => (x.count l : ℝ) * 1) fun S hS => ?_, h.mul, h.one, mul_one]
  rw [mul_one, ← sum_count_zip_card (n := n) (by rw [hS.length, hx]) (hS.lt i) l]
  push_cast; rfl

/-! ### The potential -/

/-- What the labels `L` certify about the law `T`, at a price of at most `b`. -/
structure Labelled (n M : ℕ) (T : ((ι → List ℕ) → ℝ) → ℝ) (D : ι → List (Option ℕ))
    (L : ι → List Label) (A : Finset Label) (b : ℝ) : Prop where
  shape : ∀ i, (L i).map Sum.isLeft = (D i).map Option.isSome
  mem : ∀ i, ∀ l ∈ L i, l ∈ A
  size : ∀ t, ∑ i, (L i).count (.inr t) ≤ M
  le : ∑ l ∈ A, ent (range n) (mass T L l) + M * Real.log 2 * (∑ i, joins (L i) : ℕ) +
    Real.log M * (∑ i, fresh (L i) : ℕ) ≤ b

lemma Labelled.length {b : ℝ} (h : Labelled n M T D L A b) (i : ι) :
    (L i).length = (D i).length := by simpa using congrArg List.length (h.shape i)

lemma part_eq_zero (h : IsLaw n T D) {i : ι} {x : List Label} {l : Label} (hl : l ∉ x) (c : ℕ) :
    part T i x l c = 0 := by
  rw [← h.zero, part]
  congr 1; funext S
  rw [List.count_eq_zero.mpr fun hc => hl (List.of_mem_zip hc).2, Nat.cast_zero]

/-- A riffle pools the labels of its pile. -/
lemma Labelled.riffle {b : ℝ} (h : Labelled n M T D L A b) (hT : IsLaw n T D) {i : ι}
    (hi : (D i).length ≤ M) (X : Mixer) :
    ∃ L' A', Labelled n M (fun f => T ((Action.riffle i).by X f)) ((Action.riffle i).view D)
      L' A' b := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, Sum.inr t ∉ A := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (A.image (Sum.elim id id))
    exact ⟨t, fun h => ht (mem_image.mpr ⟨_, h, rfl⟩)⟩
  set T' : ((ι → List ℕ) → ℝ) → ℝ := fun f => T ((Action.riffle i).by X f)
  set x := List.replicate (D i).length (Sum.inr t : Label)
  have hLi := h.length i
  have move : ∀ {N : Type} [AddCommMonoid N] (F : ι → List Label → N),
      ∑ j, F j (update L i x j) = F i x + ∑ j ∈ univ.erase i, F j (L j) := fun F => by
    rw [← add_sum_erase _ _ (mem_univ i), update_self]
    exact congrArg _ (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  have old : ∀ {N : Type} [AddCommMonoid N] (F : ι → List Label → N),
      ∑ j, F j (L j) = F i (L i) + ∑ j ∈ univ.erase i, F j (L j) := fun F =>
    (add_sum_erase _ _ (mem_univ i)).symm
  have other : ∀ {j}, j ≠ i → ∀ y l c, part T' j y l c = part T j y l c := fun hj y l c => by
    simp only [part, T', Action.by, update_of_ne hj, (X.perm _).const]
  have here : ∀ l c, part T' i x l c =
      if l = .inr t then ∑ a ∈ A, part T i (L i) a c else 0 := by
    intro l c
    have : part T' i x l c = T fun S => if l = .inr t then ((S i).count c : ℝ) else 0 := by
      refine hT.congr fun S hS => ?_
      refine ((X.perm (S i)).congr fun y hy => ?_).trans ((X.perm (S i)).const _)
      beta_reduce
      rw [update_self, count_zip_replicate (by rw [hy.length_eq, hS.length]), hy.count_eq]
      split <;> simp
    rw [this]
    split
    · simp only [part, ← hT.sum]
      refine hT.congr fun S hS => ?_
      rw [← sum_count_zip_label (by rw [hS.length, hLi]) (h.mem i) c]
      push_cast; rfl
    · exact hT.zero
  set rest : Label → ℕ → ℝ := fun l c => ∑ j ∈ univ.erase i, part T j (L j) l c
  have rest0 : ∀ l c, 0 ≤ rest l c := fun l c => sum_nonneg fun j _ => part_nonneg hT j _ l c
  have mass_new : mass T' (update L i x) (.inr t) = fun c => ∑ a ∈ A, part T i (L i) a c := by
    funext c
    rw [mass, move fun j y => part T' j y (.inr t) c, here, ite_eq_left rfl]
    refine add_eq_left.mpr (sum_eq_zero fun j hj => ?_)
    rw [other (ne_of_mem_erase hj), part_eq_zero hT fun hl => ht (h.mem j _ hl)]
  have mass_old : ∀ l ∈ A, mass T' (update L i x) l = rest l := fun l hl => by
    funext c
    rw [mass, move fun j y => part T' j y l c, here, ite_eq_right fun e => ht (by rwa [← e]),
      zero_add]
    exact sum_congr rfl fun j hj => other (ne_of_mem_erase hj) _ _ _
  refine ⟨update L i x, insert (.inr t) A, fun j => ?_, fun j l hl => ?_, fun a => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj; simp [x, Action.view]
    · simpa [Action.view, hj] using h.shape j
  · by_cases hj : j = i
    · subst hj; simp only [update_self, x] at hl
      rw [List.eq_of_mem_replicate hl]; exact mem_insert_self _ _
    · rw [update_of_ne hj] at hl; exact mem_insert_of_mem (h.mem j l hl)
  · rw [move fun _ y => y.count (.inr a)]
    by_cases ha : a = t
    · subst ha
      rw [sum_eq_zero fun j _ => List.count_eq_zero.mpr fun hl => ht (h.mem j _ hl)]
      simpa [x] using hi
    · have := h.size a
      rw [old fun _ y => y.count (.inr a)] at this
      have : x.count (.inr a) = 0 := List.count_eq_zero.mpr fun hl =>
        ha (Sum.inr.inj (List.eq_of_mem_replicate hl))
      omega
  · have pool := ent_sum_le (s := range n) A fun l c => part_nonneg hT i (L i) l c
    have labels := mass_entropy_le (L i) (hLi.trans_le hi) (h.mem i)
    have count : ∑ l ∈ A, ∑ c ∈ range n, part T i (L i) l c = (L i).length := by
      simp only [sum_part hT hLi]
      have : ∑ a ∈ (L i).toFinset, (L i).count a = (L i).length := by
        convert List.sum_toFinset_count_eq_length (L i)
      rw [sum_subset (fun l hl => h.mem i l (List.mem_toFinset.mp hl)) fun l _ hl =>
        List.count_eq_zero.mpr (mt List.mem_toFinset.mpr hl)] at this
      exact_mod_cast this
    rw [count] at pool
    simp only [sum_part hT hLi] at pool
    have split : ∀ l ∈ A, ent (range n) (part T i (L i) l) + ent (range n) (rest l) ≤
        ent (range n) (mass T L l) := fun l _ => by
      refine (ent_add (part_nonneg hT i _ l) (rest0 l)).trans (le_of_eq ?_)
      congr 1; funext c; exact (old fun j y => part T j y l c).symm
    have split := sum_le_sum split
    rw [sum_add_distrib] at split
    have := h.le
    rw [old fun _ y => joins y, old fun _ y => fresh y] at this
    rw [sum_insert ht, mass_new, sum_congr rfl fun l hl => by rw [mass_old l hl],
      move fun _ y => joins y, move fun _ y => fresh y, joins_replicate]
    have : fresh x = 0 := by simp [fresh, x, List.countP_replicate]
    rw [this]
    push_cast at *
    linarith

lemma zip_split {α β : Type*} (s : List α) (x : List β) (k : ℕ) :
    (s.take k).zip (x.take k) ++ (s.drop k).zip (x.drop k) = s.zip x := by
  induction k generalizing s x with
  | zero => simp
  | succ k ih => cases s <;> cases x <;> simp [ih]

lemma Labelled.cut {b : ℝ} (h : Labelled n M T D L A b) (hT : IsLaw n T D) {i j : ι} {k : ℕ}
    (hij : i ≠ j) (hj : D j = []) :
    Labelled n M (fun f => T ((Action.cut i j k).expect f)) ((Action.cut i j k).view D)
      (doCut i j k L) A b := by
  have hL : L j = [] := by simpa [hj] using h.length j
  have two : ∀ {N : Type} [AddCommMonoid N] (F : List Label → N), F [] = 0 →
      ∑ x, F (doCut i j k L x) + F (L i) = ∑ x, F (L x) + (F ((L i).take k) + F ((L i).drop k)) :=
    fun F h0 => by
      have := sum_two hij (F := fun x => F (doCut i j k L x)) (G := fun x => F (L x))
        fun x hx hy => by simp only [doCut_other hx hy]
      simpa only [hL, h0, add_zero, doCut_left, doCut_right hij] using this
  have same : mass (fun f => T ((Action.cut i j k).expect f)) (doCut i j k L) = mass T L := by
    funext l c
    have := sum_two hij
      (F := fun x => part (fun f => T ((Action.cut i j k).expect f)) x (doCut i j k L x) l c)
      (G := fun x => part T x (L x) l c) fun x hx hy => by
        simp only [part, Action.expect, doCut_other hx hy]
    simp only [hL, part_nil hT, add_zero] at this
    refine add_right_cancel (this.trans (congrArg _ ?_))
    simp only [part, Action.expect, doCut_left, doCut_right hij, ← hT.add]
    congr 1; funext S
    rw [← zip_split (S i) (L i) k, List.count_append]; push_cast; rfl
  refine ⟨fun x => ?_, fun x l hl => ?_, fun t => ?_, ?_⟩
  · by_cases hx : x = i
    · subst hx; simp [Action.view, h.shape x, List.map_take]
    by_cases hy : x = j
    · subst hy; simp [Action.view, doCut_right hij, h.shape i, List.map_drop]
    · simpa [Action.view, doCut_other hx hy] using h.shape x
  · by_cases hx : x = i
    · subst hx; rw [doCut_left] at hl; exact h.mem x l (List.mem_of_mem_take hl)
    by_cases hy : x = j
    · subst hy; rw [doCut_right hij] at hl; exact h.mem i l (List.mem_of_mem_drop hl)
    · rw [doCut_other hx hy] at hl; exact h.mem x l hl
  · have := two (fun y => y.count (.inr t)) rfl
    rw [← List.count_append, List.take_append_drop] at this
    exact (add_right_cancel this).trans_le (h.size t)
  · have j2 := two joins rfl
    have f2 := two fresh rfl
    have := le_joins_append ((L i).take k) ((L i).drop k)
    rw [List.take_append_drop] at this
    rw [fresh, fresh, fresh, ← List.countP_append, List.take_append_drop] at f2
    have f2 := add_right_cancel f2
    have j2 : ((∑ x, joins (doCut i j k L x) : ℕ) : ℝ) ≤ (∑ x, joins (L x) : ℕ) := by
      exact_mod_cast (by omega : ∑ x, joins (doCut i j k L x) ≤ ∑ x, joins (L x))
    rw [same, f2]
    refine le_trans ?_ h.le
    gcongr

lemma Labelled.stack {b : ℝ} (h : Labelled n M T D L A b) (hT : IsLaw n T D) {i j : ι}
    (hij : i ≠ j) :
    Labelled n M (fun f => T ((Action.stack i j).expect f)) ((Action.stack i j).view D)
      (doStack i j L) A (b + M * Real.log 2) := by
  have two : ∀ {N : Type} [AddCommMonoid N] (F : List Label → N), F [] = 0 →
      ∑ x, F (doStack i j L x) + (F (L i) + F (L j)) = ∑ x, F (L x) + F (L i ++ L j) :=
    fun F h0 => by
      have := sum_two hij (F := fun x => F (doStack i j L x)) (G := fun x => F (L x))
        fun x hx hy => by simp only [doStack_other hx hy]
      simpa only [h0, add_zero, doStack_left hij, doStack_right] using this
  have same : mass (fun f => T ((Action.stack i j).expect f)) (doStack i j L) = mass T L := by
    funext l c
    have := sum_two hij
      (F := fun x => part (fun f => T ((Action.stack i j).expect f)) x (doStack i j L x) l c)
      (G := fun x => part T x (L x) l c) fun x hx hy => by
        simp only [part, Action.expect, doStack_other hx hy]
    refine add_right_cancel (this.trans (congrArg _ ?_))
    simp only [part, Action.expect, doStack_left hij, doStack_right, ← hT.add]
    refine hT.congr fun S hS => ?_
    rw [List.zip_append (by rw [hS.length, h.length]), List.count_append]; simp
  refine ⟨fun x => ?_, fun x l hl => ?_, fun t => ?_, ?_⟩
  · by_cases hx : x = i
    · subst hx; simp [Action.view, doStack_left hij, h.shape]
    by_cases hy : x = j
    · subst hy; simp [Action.view]
    · simpa [Action.view, doStack_other hx hy] using h.shape x
  · by_cases hx : x = i
    · subst hx; rw [doStack_left hij] at hl
      exact (List.mem_append.mp hl).elim (h.mem x l) (h.mem j l)
    by_cases hy : x = j
    · subst hy; simp at hl
    · rw [doStack_other hx hy] at hl; exact h.mem x l hl
  · have := two (fun y => y.count (.inr t)) rfl
    rw [List.count_append] at this
    exact (add_right_cancel this).trans_le (h.size t)
  · have j2 := two joins rfl
    have f2 := two fresh rfl
    have := joins_append_le (L i) (L j)
    rw [fresh, fresh, fresh, List.countP_append] at f2
    have f2 := add_right_cancel f2
    have j2 : ((∑ x, joins (doStack i j L x) : ℕ) : ℝ) ≤ (∑ x, joins (L x) : ℕ) + 1 := by
      exact_mod_cast (by omega : ∑ x, joins (doStack i j L x) ≤ ∑ x, joins (L x) + 1)
    rw [same, f2]
    have l2 : 0 ≤ (M : ℝ) * Real.log 2 := by have := Real.log_nonneg (one_le_two (α := ℝ)); positivity
    have := mul_le_mul_of_nonneg_left j2 l2
    have := h.le
    linarith

/-! ### The start of a script -/

lemma negMulLog_nat (m : ℕ) : Real.negMulLog m ≤ 0 := by
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Real.log_natCast_nonneg m)
  rw [Real.negMulLog]; linarith

lemma labelled_start (r : ι) :
    Labelled n M (fun f => Script.expect [] f (newDeck n r)) (newView n r)
      (onePile r ((List.range n).map Sum.inl)) ((range n).image Sum.inl) (n * Real.log M) := by
  classical
  have hT : IsLaw n (fun f => Script.expect [] f (newDeck n r)) (newView n r) :=
    isLaw (cap := M) (as := []) trivial
  set L : ι → List Label := onePile r ((List.range n).map Sum.inl)
  refine ⟨fun i => ?_, fun i l hl => ?_, fun t => ?_, ?_⟩
  · by_cases hi : i = r
    · subst hi; simp [L, onePile_same]
    · simp [L, onePile_other hi]
  · by_cases hi : i = r
    · subst hi; simpa [L, onePile_same] using hl
    · simp [L, onePile_other hi] at hl
  · rw [sum_eq_zero fun i _ => List.count_eq_zero.mpr fun hl => ?_]
    · exact Nat.zero_le _
    by_cases hi : i = r
    · subst hi; simp [L, onePile_same] at hl
    · simp [L, onePile_other hi] at hl
  · have zero : ∀ l ∈ (range n).image Sum.inl,
        ent (range n) (mass (fun f => Script.expect [] f (newDeck n r)) L l) ≤ 0 := by
      intro l hl
      have one : ∑ c ∈ range n, mass (fun f => Script.expect [] f (newDeck n r)) L l c = 1 := by
        simp only [mass]
        rw [sum_comm, sum_congr rfl fun i _ => sum_part hT (x := L i) (l := l) ?_]
        · rw [sum_onePile r _ (fun x => (x.count l : ℝ)) (by simp)]
          obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
          rw [List.count_eq_one_of_mem]
          · simp
          · exact (List.nodup_range).map Sum.inl_injective
          · simpa using ha
        · by_cases hi : i = r
          · subst hi; simp [L, onePile_same]
          · simp [L, onePile_other hi]
      rw [ent, one, Real.negMulLog_one, sub_zero]
      refine sum_nonpos fun c _ => ?_
      simp only [mass, part, Script.expect]
      exact_mod_cast negMulLog_nat _
    have j0 : ∑ i, joins (L i) = 0 := by
      rw [sum_onePile r _ joins rfl]
      generalize List.range n = x
      induction x with
      | nil => rfl
      | cons a x ih => cases x with
        | nil => rfl
        | cons b x => simpa [joins, coarse] using ih
    have f0 : ∑ i, fresh (L i) = n := by
      rw [sum_onePile r _ fresh rfl]
      simp [fresh, List.countP_map, Function.comp_def]
    have := sum_nonpos zero
    rw [j0, f0]; push_cast; linarith

lemma labelled_total {as : Script ι} {r : ι} {T : ((ι → List ℕ) → ℝ) → ℝ} (H : Handled n r as T)
    (h : as.Legal M (newView n r)) :
    ∃ L A, Labelled n M T (as.view (newView n r)) L A
      (n * Real.log M + M * Real.log 2 * (as.total Action.stackCount (newView n r) : ℕ)) := by
  induction H with
  | new => exact ⟨_, _, by simpa [Script.total, Script.view, Script.expect] using labelled_start r⟩
  | step H a X ih =>
    rw [Script.legal_snoc] at h
    obtain ⟨L, A, ih⟩ := ih h.1
    have hT := H.isLaw h.1
    simp only [Script.total_snoc, Script.view_snoc]
    cases a with
    | riffle i => simpa [Action.stackCount] using ih.riffle hT h.2.2 X
    | cut i j k => exact ⟨_, _, by simpa [Action.stackCount, Action.by, Action.expect] using ih.cut hT h.2.1 h.2.2.1⟩
    | stack i j =>
      refine ⟨doStack i j L, A, ?_⟩
      have := ih.stack hT h.2.1
      simp only [Action.stackCount]
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc]
      exact this

/-! ### The end of a script -/

/-- A law on `n` cards that gives no set more than `ε` too much has almost full entropy. -/
lemma entropy_ge (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) {q : ℕ → ℝ} (h0 : ∀ c, 0 ≤ q c)
    (h1 : ∑ c ∈ range n, q c = 1) (h : ∀ B ⊆ range n, ∑ c ∈ B, q c ≤ #B / n + ε) :
    Real.log n - (1 + n * ε) * Real.log (1 + n * ε) / n ≤ ∑ c ∈ range n, Real.negMulLog (q c) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set E := n * ε
  have hE : 0 < E := by positivity
  set B := (range n).filter fun c => 1 < (n : ℝ) * q c
  have hB := h B (filter_subset _ _)
  set F := (1 + E) * Real.log (1 + E)
  have hF : 0 ≤ F := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  -- the chord of `y log y` over `[1, 1 + E]`
  have chord : ∀ c ∈ B, (n : ℝ) * q c * Real.log (n * q c) ≤ (n * q c - 1) / E * F := by
    intro c hc
    have hc := mem_filter.mp hc
    have := h {c} (by simpa using hc.1)
    simp only [sum_singleton, card_singleton, Nat.cast_one] at this
    have top : (n : ℝ) * q c - 1 ≤ E := by
      have := mul_le_mul_of_nonneg_left this hn'.le
      have e : (n : ℝ) * (1 / n + ε) = 1 + E := by field_simp; rfl
      linarith
    have conv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr zero_le_one)
      (Set.mem_Ici.mpr (by linarith : 0 ≤ 1 + E))
      (show 0 ≤ 1 - ((n : ℝ) * q c - 1) / E by rw [sub_nonneg, div_le_one hE]; exact top) (show 0 ≤ ((n : ℝ) * q c - 1) / E from div_nonneg (by linarith [hc.2]) hE.le) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, mul_one, zero_add] at conv
    have e : 1 - ((n : ℝ) * q c - 1) / E + (n * q c - 1) / E * (1 + E) = n * q c := by field_simp; ring
    rwa [e] at conv
  have small : ∀ c ∈ range n, c ∉ B → (n : ℝ) * q c * Real.log (n * q c) ≤ 0 := fun c hc hb =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn'.le (h0 c)) (Real.log_nonpos
      (mul_nonneg hn'.le (h0 c)) (not_lt.mp fun h => hb (mem_filter.mpr ⟨hc, h⟩)))
  have total : ∑ c ∈ range n, (n : ℝ) * q c * Real.log (n * q c) ≤ F := by
    rw [← sum_filter_add_sum_filter_not (range n) fun c => 1 < (n : ℝ) * q c]
    have a := sum_le_sum chord
    have b := sum_nonpos fun c (hc : c ∈ (range n).filter fun c => ¬ 1 < (n : ℝ) * q c) =>
      small c (mem_filter.mp hc).1 fun h => (mem_filter.mp hc).2 (mem_filter.mp h).2
    rw [← sum_mul, ← sum_div, sum_sub_distrib, ← mul_sum, sum_const, nsmul_one] at a
    have w : ((n : ℝ) * ∑ c ∈ B, q c - #B) / E ≤ 1 := by
      rw [div_le_one hE]
      have := mul_le_mul_of_nonneg_left hB hn'.le
      have e : (n : ℝ) * (#B / n + ε) = #B + E := by field_simp; rfl
      linarith
    have := mul_le_mul_of_nonneg_right w hF
    linarith
  have each : ∀ c, Real.negMulLog (q c) = q c * Real.log n - n * q c * Real.log (n * q c) / n := by
    intro c
    rcases (h0 c).eq_or_lt with h | h
    · simp [← h]
    · rw [Real.log_mul hn'.ne' h.ne', Real.negMulLog]; field_simp; ring
  rw [sum_congr rfl fun c _ => each c, sum_sub_distrib, ← sum_mul, h1, ← sum_div]
  have := div_le_div_of_nonneg_right total hn'.le
  linarith

lemma count_eq_sum {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α] (a : α) (y : List α) :
    y.count a = ∑ p ∈ range y.length, if y[p]? = some a then 1 else 0 := by
  induction y with
  | nil => simp
  | cons b y ih =>
    rw [List.count_cons, List.length_cons, sum_range_succ', ih]
    simp

/-- Probability that card `c` ends at position `p` of pile `i`. -/
noncomputable def place (T : ((ι → List ℕ) → ℝ) → ℝ) (i : ι) (p c : ℕ) : ℝ :=
  open Classical in T fun S => if (S i)[p]? = some c then 1 else 0

lemma part_eq_sum (h : IsLaw n T D) {i : ι} {x : List Label} (hx : x.length = (D i).length)
    (l : Label) (c : ℕ) :
    part T i x l c = ∑ p ∈ range x.length, if x[p]? = some l then place T i p c else 0 := by
  classical
  have : ∀ p, (if x[p]? = some l then place T i p c else 0) =
      T fun S => if (S i)[p]? = some c ∧ x[p]? = some l then 1 else 0 := by
    intro p
    by_cases e : x[p]? = some l
    · simp only [e, and_true, ite_true, place]
    · simp only [e, and_false, ite_false, h.zero]
  simp only [this, ← h.sum]
  refine h.congr fun S hS => ?_
  rw [count_eq_sum, List.length_zip, hS.length, ← hx, min_self]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  simp only [List.getElem?_zip_eq_some]

/-- The entropy of the labels is at least that of the positions. -/
lemma entropy_labels (hT : IsLaw n T D) {i : ι} {x : List Label} (hx : x.length = (D i).length)
    {A : Finset Label} (hA : ∀ l ∈ x, l ∈ A) :
    ∑ p ∈ range x.length, ent (range n) (place T i p) ≤ ∑ l ∈ A, ent (range n) (part T i x l) := by
  classical
  have place0 : ∀ p c, 0 ≤ place T i p c := fun p c => by
    rw [← hT.zero]; exact hT.mono _ _ fun S _ => by split <;> norm_num
  have one : ∀ l ∈ A, ∑ p ∈ range x.length, (if x[p]? = some l then ent (range n) (place T i p) else 0) ≤
      ent (range n) (part T i x l) := by
    intro l _
    have := sum_ent_le (s := range n) (range x.length)
      (a := fun p c => if x[p]? = some l then place T i p c else 0)
      fun p c => by split; exacts [place0 p c, le_rfl]
    rw [show part T i x l = fun c => _ from funext (part_eq_sum hT hx l)]
    refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) this
    split
    · rfl
    · exact ent_zero.symm
  refine le_trans (le_of_eq ?_) (sum_le_sum one)
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.mp hp
  rw [List.getElem?_eq_getElem hp, sum_eq_single_of_mem _ (hA _ (List.getElem_mem hp))]
  · simp
  · intro l _ hl; simp [Ne.symm hl]

/-- Uniformly, a set `B` of cards holds a given position with probability `#B / n`. -/
lemma card_place {p : ℕ} (hp : p < n) {B : Finset ℕ} (hB : B ⊆ range n) :
    (#{σ : Equiv.Perm (Fin n) | ∃ c ∈ B, (deck σ)[p]? = some c} : ℝ) / n.factorial = #B / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le p).trans_lt hp
  have e : ∀ σ : Equiv.Perm (Fin n), (∃ c ∈ B, (deck σ)[p]? = some c) ↔ (σ ⟨p, hp⟩ : ℕ) ∈ B := by
    intro σ; simp [deck, hp]
  have : n * #{σ : Equiv.Perm (Fin n) | ∃ c ∈ B, (deck σ)[p]? = some c} = #B * n.factorial := by
    simp only [e]
    rw [card_eq_sum_card_fiberwise (t := B) (f := fun σ => (σ ⟨p, hp⟩ : ℕ))
      (by intro σ hσ; simpa using hσ), mul_sum, ← smul_eq_mul (a := #B), ← sum_const]
    refine sum_congr rfl fun c hc => ?_
    rw [← card_value ⟨p, hp⟩ ⟨c, mem_range.mp (hB hc)⟩, filter_filter]
    congr 2; ext σ
    simp only [mem_filter, mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  rw [div_eq_div_iff (by positivity) hn.ne']
  have : (n : ℝ) * #{σ : Equiv.Perm (Fin n) | ∃ c ∈ B, (deck σ)[p]? = some c} = #B * n.factorial := by
    exact_mod_cast this
  linarith

/-- **Mixing.**  Spreading the cards over the deck takes stacks, whatever is done to the piles in hand. -/
theorem Script.Plays.mixing_by {as : Script ι} {r r' : ι} (h : as.Plays M n r r')
    {T : ((ι → List ℕ) → ℝ) → ℝ} (H : Handled n r as T) (hn : 0 < n)
    {ε : ℝ} (hε : lawTV n T r' ≤ ε) (h0 : 0 < ε) (hu : 1 / n + ε < 1) :
    n * Real.log n + (n - M) * Real.log 2 ≤ n * Real.log M +
      M * Real.log 2 * (as.total Action.stackCount (newView n r) : ℕ) +
        (1 + n * ε) * Real.log (1 + n * ε) := by
  classical
  obtain ⟨L, A, lab⟩ := labelled_total H h.legal
  have hT := H.isLaw h.legal
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have len : (L r').length = n := (lab.length r').trans h.length
  have none : ∀ i ≠ r', L i = [] := fun i hi => by simpa [h.ends i hi] using lab.length i
  have mass_eq : ∀ l, mass T L l = part T r' (L r') l := fun l => by
    funext c
    exact sum_eq_single r' (fun i _ hi => by rw [none i hi, part_nil hT]) (by simp)
  -- no card is unriffled, so labels change at least `n / M - 1` times
  have riffled : ∀ l ∈ L r', ∃ t, l = .inr t := by
    have k0 := h.none_known_by H (lt_of_le_of_lt (add_le_add_right hε _) hu)
    have := congrArg (List.countP id) (lab.shape r')
    simp only [List.countP_map, Function.id_comp] at this
    rw [known] at k0
    rw [k0, List.countP_eq_zero] at this
    intro l hl
    have := this l hl
    cases l with
    | inl c => simp at this
    | inr t => exact ⟨t, rfl⟩
  have joined : n ≤ M * (joins (L r') + 1) := by
    calc n = ∑ l ∈ (L r').toFinset, (L r').count l := by
          rw [← len]; symm; convert List.sum_toFinset_count_eq_length (L r')
      _ ≤ ∑ _l ∈ (L r').toFinset, M := sum_le_sum fun l hl => by
          obtain ⟨t, rfl⟩ := riffled l (List.mem_toFinset.mp hl)
          exact (single_le_sum (f := fun i => (L i).count (.inr t)) (fun _ _ => Nat.zero_le _)
            (mem_univ r')).trans (lab.size t)
      _ = M * #(L r').toFinset := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (le_trans (le_of_eq ?_) (card_coarse_le (L r')))
    rw [← card_image_of_injOn (f := coarse)]
    · congr 1; ext; simp
    intro a ha b hb e
    obtain ⟨s, rfl⟩ := riffled a (by simpa using ha)
    obtain ⟨t, rfl⟩ := riffled b (by simpa using hb)
    simpa [coarse] using e
  -- every position has almost full entropy
  have full : ∀ p ∈ range n, Real.log n - (1 + n * ε) * Real.log (1 + n * ε) / n ≤
      ent (range n) (place T r' p) := by
    intro p hp
    have hp := mem_range.mp hp
    have pool : ∀ B : Finset ℕ, ∑ c ∈ B, place T r' p c =
        T fun S => if ∃ c ∈ B, (S r')[p]? = some c then 1 else 0 := by
      intro B
      simp only [place, ← hT.sum]
      congr 1; funext S
      cases e : (S r')[p]? with
      | none => simp
      | some a => simp
    have sum1 : ∑ c ∈ range n, place T r' p c = 1 := by
      rw [pool]
      refine (hT.congr fun S hS => ?_).trans hT.one
      have hp' : p < (S r').length := by rw [hS.length, h.length]; exact hp
      exact ite_eq_left ⟨(S r')[p], mem_range.mpr (hS.lt r' _ (List.getElem_mem hp')),
        List.getElem?_eq_getElem hp'⟩
    rw [ent, sum1, Real.negMulLog_one, sub_zero]
    refine entropy_ge hn h0 (fun c => ?_) sum1 fun B hB => ?_
    · rw [← hT.zero]; exact hT.mono _ _ fun S _ => by split <;> norm_num
    · rw [pool, ← card_place hp hB]
      exact (hT.event_le h.ends fun l => ∃ c ∈ B, l[p]? = some c).trans (add_le_add_right hε _)
  have full := sum_le_sum full
  have labels := entropy_labels hT (lab.length r') (lab.mem r')
  rw [len] at labels
  rw [sum_const, card_range, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ hn'.ne'] at full
  have le := lab.le
  simp only [mass_eq] at le
  rw [sum_eq_single r' (fun i _ hi => by simp [none i hi, joins]) (by simp)] at le
  have f0 : (0 : ℝ) ≤ Real.log M * (∑ i, fresh (L i) : ℕ) :=
    mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have joined : (n : ℝ) ≤ M * (joins (L r') + 1) := by exact_mod_cast joined
  have := mul_le_mul_of_nonneg_right joined (Real.log_nonneg (one_le_two (α := ℝ)))
  linarith

theorem Script.Plays.mixing {as : Script ι} {r r' : ι} (h : as.Plays M n r r') (hn : 0 < n)
    {ε : ℝ} (hε : as.tv n r r' ≤ ε) (h0 : 0 < ε) (hu : 1 / n + ε < 1) :
    n * Real.log n + (n - M) * Real.log 2 ≤ n * Real.log M +
      M * Real.log 2 * (as.total Action.stackCount (newView n r) : ℕ) +
        (1 + n * ε) * Real.log (1 + n * ε) := h.mixing_by (handled_expect r as) hn hε h0 hu

/-- The same as a check on rational numbers: `s` stacks are too few. -/
theorem Script.Plays.stacks_gt_by {as : Script ι} {r r' : ι} (h : as.Plays M n r r')
    {T : ((ι → List ℕ) → ℝ) → ℝ} (H : Handled n r as T) (hn : 0 < n)
    (hM : 0 < M) {ε : ℚ} (hε : lawTV n T r' ≤ ε) (h0 : 0 < ε) (hu : 1 / n + ε < 1) (s a : ℕ)
    (ha : 1 + n * ε ≤ a)
    (hs : (M : ℚ) ^ n * 2 ^ (M * (s + 1)) * (1 + n * ε) ^ a < n ^ n * 2 ^ n) :
    s < as.total Action.stackCount (newView n r) := by
  by_contra hle
  have mix := h.mixing_by H hn hε (by exact_mod_cast h0)
    (by have := (Rat.cast_lt (K := ℝ)).mpr hu; push_cast at this; exact this)
  have hs := (Rat.cast_lt (K := ℝ)).mpr hs
  have ha := (Rat.cast_le (K := ℝ)).mpr ha
  have e0 : (0 : ℝ) < ε := by exact_mod_cast h0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  push_cast at hs ha
  have q : (1 : ℝ) ≤ 1 + n * ε := by have := mul_pos hn' e0; linarith
  have q0 : (0 : ℝ) < 1 + n * ε := by linarith
  have := Real.log_lt_log (by positivity) hs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at this
  simp only [Real.log_pow] at this
  push_cast at this
  have h1 := mul_le_mul_of_nonneg_right ha (Real.log_nonneg q)
  have h2 : ((as.total Action.stackCount (newView n r) : ℕ) : ℝ) ≤ s := by exact_mod_cast not_lt.mp hle
  have h3 := mul_le_mul_of_nonneg_left h2
    (mul_nonneg hM'.le (Real.log_nonneg (one_le_two (α := ℝ))))
  linarith

theorem Script.Plays.stacks_gt {as : Script ι} {r r' : ι} (h : as.Plays M n r r') (hn : 0 < n)
    (hM : 0 < M) {ε : ℚ} (hε : as.tv n r r' ≤ ε) (h0 : 0 < ε) (hu : 1 / n + ε < 1) (s a : ℕ)
    (ha : 1 + n * ε ≤ a)
    (hs : (M : ℚ) ^ n * 2 ^ (M * (s + 1)) * (1 + n * ε) ^ a < n ^ n * 2 ^ n) :
    s < as.total Action.stackCount (newView n r) :=
  h.stacks_gt_by (handled_expect r as) hn hM hε h0 hu s a ha hs

end Shufflemath.HumanTime
