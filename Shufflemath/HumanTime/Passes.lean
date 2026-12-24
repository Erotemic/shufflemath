module

public import Shufflemath.HumanTime.LowerBound
public import Shufflemath.FiniteDeck.RifflePassOptimality

@[expose] public section

/-!
# Repeated riffles of one pile

`expect_passes`: `r` passes over a pile of `s` cards rearrange it by the `r`-fold
riffle law, whose distance `rifflePassTV s r` from uniform is known exactly.
`passes_ge`: so for a statistic in `[0, 1]` they are as good as a uniform order of
the pile, up to `rifflePassTV s r`.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

variable {ι : Type*} [DecidableEq ι] {s : ℕ}

/-- Expectation under an exact finite law. -/
noncomputable def ex {α : Type*} [Fintype α] (p : Dist α) (g : α → ℝ) : ℝ :=
  ∑ x, (Dist.mass p x : ℝ) * g x

/-- Expectation over a uniform order of `s` cards. -/
noncomputable def avg (g : Perm (Fin s) → ℝ) : ℝ := (∑ σ, g σ) / s.factorial

lemma ex_map {α β : Type*} [Fintype α] [Fintype β] (p : Dist α) (F : α → β) (g : β → ℝ) :
    ex (p.map F) g = ex p fun x => g (F x) := by
  classical
  simp only [ex, Dist.map_mass_eq_univ_fiber]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (F x)] <;> simp +contextual [eq_comm]

lemma ex_uniform {α : Type*} [Fintype α] [Nonempty α] (g : α → ℝ) :
    ex (GSR.uniformDist α) g = (∑ x, g x) / Fintype.card α := by
  simp [ex, GSR.mass_uniformDist, div_eq_inv_mul, Finset.mul_sum]

lemma coin_eq_sum (F : List Bool → ℝ) :
    coin s F = (∑ w : Fin s → Bool, F (List.ofFn w)) / 2 ^ s := by
  induction s generalizing F with
  | zero => simp [coin]
  | succ s ih =>
    rw [coin, ih, ih, ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
    simp [Fin.consEquiv, pow_succ]
    ring

lemma count_take_ofFn (w : Fin s → Bool) (b : Bool) (h : ℕ) (hh : h ≤ s) :
    ((List.ofFn w).take h).count b =
      (Finset.univ.filter fun j : Fin s => w j = b ∧ (j : ℕ) < h).card := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hlt : h < s := hh
    rw [List.take_succ_eq_append_getElem (by simpa using hlt), List.count_append, ih hlt.le,
      List.getElem_ofFn]
    by_cases e : w ⟨h, hlt⟩ = b
    · have : (Finset.univ.filter fun j : Fin s => w j = b ∧ (j : ℕ) < h + 1) =
          insert ⟨h, hlt⟩ (Finset.univ.filter fun j : Fin s => w j = b ∧ (j : ℕ) < h) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        constructor
        · rintro ⟨h1, h2⟩; by_cases c : (j : ℕ) = h
          · exact .inl c
          · exact .inr ⟨h1, by omega⟩
        · rintro (c | ⟨h1, h2⟩)
          · exact ⟨by rw [← e]; congr 1; exact Fin.ext c, by omega⟩
          · exact ⟨h1, by omega⟩
      rw [this, Finset.card_insert_of_notMem (by simp)]
      simp [e]
    · have : (Finset.univ.filter fun j : Fin s => w j = b ∧ (j : ℕ) < h + 1) =
          Finset.univ.filter fun j : Fin s => w j = b ∧ (j : ℕ) < h := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine and_congr_right fun h1 => ⟨fun h2 => ?_, fun h2 => by omega⟩
        by_contra c
        exact e (by rw [← h1]; congr 1; exact Fin.ext (by simp; omega))
      rw [this]
      simp [e]

lemma src_ofFn (w : Fin s → Bool) (p : Fin s) :
    src (List.ofFn w) p = wordDestEquiv s w p := by
  have hw := split_word (w := List.ofFn w) (h := p) (by simp)
  have hp : (List.ofFn w)[(p : ℕ)]?.getD false = w p := by simp
  have cut : (List.ofFn w).count false = cutOf s w := by
    have := count_take_ofFn w false s le_rfl
    rw [List.take_of_length_le (by simp)] at this
    rw [this, cutOf]; congr 1; ext j; simp
  rw [wordDestEquiv_coe, wordDestFn_val, src, source, ← hw, hp, cut,
    count_take_ofFn w true p p.isLt.le, count_take_ofFn w false p p.isLt.le]
  cases h : w p <;> simp [rCount, lCount]

lemma riffle_ofFn (w : Fin s → Bool) (v : Fin s → ℕ) :
    riffle (List.ofFn w) (List.ofFn v) = List.ofFn (v ∘ wordDestEquiv s w) := by
  have hl : (List.ofFn w).length = (List.ofFn v).length := by simp
  refine List.ext_getElem? fun h => ?_
  by_cases hh : h < s
  · rw [riffle_src hl (by simpa using hh), src_ofFn w ⟨h, hh⟩]
    simp [hh]
  · rw [List.getElem?_eq_none (by simp [length_riffle hl]; omega),
      List.getElem?_eq_none (by simp; omega)]

lemma ex_conv (p q : Dist (Perm (Fin s))) (g : Perm (Fin s) → ℝ) :
    ex (conv p q) g = ex p fun x => ex q fun y => g (x * y) := by
  classical
  have m : ∀ x y, Dist.mass (distProductFinsupp p q) (x, y) = Dist.mass p x * Dist.mass q y :=
    distProductFinsupp_mass p q
  rw [conv, ex_map, ex, Fintype.sum_prod_type]
  simp only [ex, m, Finset.mul_sum]
  push_cast
  simp only [mul_assoc]

/-- One pass. -/
lemma coin_riffle (v : Fin s → ℕ) (f : List ℕ → ℝ) :
    coin s (fun w => f (riffle w (List.ofFn v))) =
      ex (singleRiffleLaw s) fun σ => f (List.ofFn (v ∘ σ)) := by
  rw [singleRiffleLaw, ex_map, ex_uniform, coin_eq_sum]
  simp [riffle_ofFn]

/-- `r` passes. -/
theorem expect_passes (i : ι) (r : ℕ) (f : (ι → List ℕ) → ℝ) (S : ι → List ℕ)
    (v : Fin s → ℕ) (h : S i = List.ofFn v) :
    Script.expect (List.replicate r (.riffle i)) f S =
      ex (powConv (singleRiffleLaw s) r) fun σ => f (update S i (List.ofFn (v ∘ σ))) := by
  induction r generalizing f with
  | zero =>
    have e : powConv (singleRiffleLaw s) 0 = Dist.pointMass (1 : Perm (Fin s)) := rfl
    have u : update S i (List.ofFn v) = S := by rw [← h, update_eq_self]
    classical
    rw [e, ex, Finset.sum_eq_single 1] <;>
      simp +contextual [Script.expect, Dist.mass_pointMass, u]
  | succ r ih =>
    rw [List.replicate_succ', Script.expect_snoc, ih, powConv_succ', ex_conv]
    congr 1; funext σ
    simp only [Action.expect, update_self, List.length_ofFn, update_idem]
    exact coin_riffle (v ∘ σ) fun l => f (update S i l)

/-- The values of `g` fit in a window of width `w`. -/
def Within {α : Type*} (w : ℝ) (g : α → ℝ) : Prop := ∃ lo, ∀ x, lo ≤ g x ∧ g x ≤ lo + w

lemma Within.nonneg {α : Type*} [h : Nonempty α] {w : ℝ} {g : α → ℝ} (hg : Within w g) :
    0 ≤ w := by
  obtain ⟨lo, hg⟩ := hg; obtain ⟨x⟩ := h; linarith [hg x]

lemma Within.comp {α β : Type*} {w : ℝ} {g : α → ℝ} (hg : Within w g) (F : β → α) :
    Within w fun x => g (F x) := hg.imp fun _ h x => h (F x)

lemma sum_mass {α : Type*} [Fintype α] (p : Dist α) : ∑ x, (Dist.mass p x : ℝ) = 1 := by
  exact_mod_cast Dist.sum_mass p

/-- Changing the law costs the width of the window times the distance. -/
lemma ex_ge_avg (p : Dist (Perm (Fin s))) {g : Perm (Fin s) → ℝ} {w : ℝ} (hg : Within w g) :
    avg g - w * (Dist.tv p (GSR.uniformDist _) : ℚ) ≤ ex p g := by
  have hw := hg.nonneg
  obtain ⟨lo, hg⟩ := hg
  set u := GSR.uniformDist (Perm (Fin s))
  have hu : avg g = ex u g := by rw [ex_uniform, avg, Fintype.card_perm, Fintype.card_fin]
  have tv : ((Dist.tv p u : ℚ) : ℝ) = 1 / 2 * ∑ σ, |(Dist.mass p σ : ℝ) - Dist.mass u σ| := by
    simp [Dist.tv, vectorTV]
  have key : ∑ σ, ((Dist.mass u σ : ℝ) - Dist.mass p σ) * (g σ - (lo + w / 2)) ≤
      ∑ σ, |(Dist.mass p σ : ℝ) - Dist.mass u σ| * (w / 2) :=
    Finset.sum_le_sum fun σ _ => by
      rw [abs_sub_comm]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [(hg σ).1], by linarith [(hg σ).2]⟩) (abs_nonneg _)
  have split : ∑ σ, ((Dist.mass u σ : ℝ) - Dist.mass p σ) * (g σ - (lo + w / 2)) =
      ex u g - ex p g -
        (lo + w / 2) * (∑ σ, (Dist.mass u σ : ℝ) - ∑ σ, (Dist.mass p σ : ℝ)) := by
    simp only [ex, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [split, sum_mass, sum_mass, ← Finset.sum_mul] at key
  rw [hu, tv]; linarith

lemma ex_mono {α : Type*} [Fintype α] (p : Dist α) {g h : α → ℝ} (l : ∀ x, g x ≤ h x) :
    ex p g ≤ ex p h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (l x)
    (by exact_mod_cast Dist.mass_nonneg p x)

lemma ex_sub_const {α : Type*} [Fintype α] (p : Dist α) (g : α → ℝ) (c : ℝ) :
    ex p (fun x => g x - c) = ex p g - c := by
  simp [ex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mass]

lemma Within.ex {α β : Type*} [Fintype β] {w : ℝ} {g : β → ℝ} (hg : Within w g)
    (K : α → Dist β) : Within w fun x => ex (K x) g := by
  obtain ⟨lo, hg⟩ := hg
  have c : ∀ (p : Dist β) (z : ℝ), HumanTime.ex p (fun _ => z) = z := fun p z => by
    simp [HumanTime.ex, ← Finset.sum_mul, sum_mass]
  exact ⟨lo, fun x => ⟨(c _ _).ge.trans (ex_mono _ fun y => (hg y).1),
    (ex_mono _ fun y => (hg y).2).trans (c _ _).le⟩⟩

/-- `r` passes are as good as a uniform order for what comes next (`F`), if that is worth
at least `g - δ`, up to the width of `g` times the distance of `r` passes. -/
theorem passes_ge (i : ι) (r : ℕ) {F : (ι → List ℕ) → ℝ} (S : ι → List ℕ) (v : Fin s → ℕ)
    (h : S i = List.ofFn v) (hs : 0 < s) {g : Perm (Fin s) → ℝ} {w δ : ℝ} (hg : Within w g)
    (below : ∀ σ, g σ - δ ≤ F (update S i (List.ofFn (v ∘ σ)))) :
    avg g - (w * (rifflePassTV s r : ℚ) + δ) ≤
      Script.expect (List.replicate r (.riffle i)) F S := by
  rw [expect_passes i r F S v h, rifflePassTV_eq_tv s hs r]
  have := ex_mono (powConv (singleRiffleLaw s) r) below
  rw [ex_sub_const] at this
  linarith [ex_ge_avg (powConv (singleRiffleLaw s) r) hg]

/-! ### Scripts, piece by piece -/

lemma Script.expect_append (as bs : Script ι) (f : (ι → List ℕ) → ℝ) :
    Script.expect (as ++ bs) f = Script.expect as (Script.expect bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Script.expect, ih]

/-! ### Legality is decidable -/

instance (cap : ℕ) : ∀ (a : Action ι) (D : ι → List (Option ℕ)), Decidable (a.Legal cap D)
  | .riffle _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .cut _ _ _, _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  | .stack _ _, _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableLegal (cap : ℕ) :
    ∀ (as : Script ι) (D : ι → List (Option ℕ)), Decidable (as.Legal cap D)
  | [], _ => inferInstanceAs (Decidable True)
  | a :: as, D => @instDecidableAnd _ _ _ (decidableLegal cap as (a.view D))

end Shufflemath.HumanTime
