module

public import Shufflemath.HumanTime.Blocks

@[expose] public section

/-!
# Spaces of statistics are large, but for four small ones

Let `V` be a space of statistics of `N` cards that is closed under renaming the cards.  If `N > a b`, it has a statistic that is symmetric in more
than `a` cards or one that changes sign when any two of more than `b` cards are exchanged (`exists_column`).  Multiplying by the sign of the order
turns the second case into the first, and cards that a statistic does not tell apart give many copies.  So `V` has a large dimension unless
it, or its product with the sign, has a statistic of at most one card (`dim_big`).

This takes the place of the dimensions of the irreducible representations of the symmetric group.
-/

namespace Shufflemath.HumanTime

open Finset Equiv

variable {N : ℕ}

/-- `f` does not tell the cards `F` apart. -/
def Alike (F : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop := ∀ a ∈ F, ∀ b ∈ F, ∀ σ, f (σ * swap a b) = f σ

/-- Exchanging two of the cards `G` changes the sign of `f`. -/
def Turns (G : Finset (Fin N)) (f : Perm (Fin N) → ℝ) : Prop := ∀ a ∈ G, ∀ b ∈ G, a ≠ b → ∀ σ, f (σ * swap a b) = -f σ

/-- One more card. -/
lemma Turns.insert {G : Finset (Fin N)} {f : Perm (Fin N) → ℝ} (h : Turns G f) {c : Fin N} (hc : c ∉ G) :
    Turns (insert c G) fun σ => f σ - ∑ j ∈ G, f (σ * swap c j) := by
  have ne : ∀ {j}, j ∈ G → j ≠ c := fun hj e => hc (e ▸ hj)
  -- `c` with a card of `G`
  have one : ∀ a ∈ G, ∀ σ, f (σ * swap c a) - ∑ j ∈ G, f (σ * swap c a * swap c j) = -(f σ - ∑ j ∈ G, f (σ * swap c j)) := by
    intro a ha σ
    rw [← add_sum_erase G _ ha, ← add_sum_erase G (fun j => f (σ * swap c j)) ha, mul_assoc σ, swap_mul_self, mul_one]
    have : ∑ j ∈ G.erase a, f (σ * swap c a * swap c j) = -∑ j ∈ G.erase a, f (σ * swap c j) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ja, hj⟩ := mem_erase.mp hj
      rw [← h j hj a ha ja, mul_assoc, mul_assoc, Equiv.swap_mul_eq_mul_swap, swap_inv, swap_apply_left,
        swap_apply_of_ne_of_ne (ne ha) ja.symm]
    rw [this]; ring
  intro a ha b hb ab σ
  rcases mem_insert.mp ha with rfl | ha'
  · exact one b (mem_of_mem_insert_of_ne hb ab.symm) σ
  rcases mem_insert.mp hb with rfl | hb'
  · rw [swap_comm]; exact one a ha' σ
  · have : ∑ j ∈ G, f (σ * swap a b * swap c j) = -∑ j ∈ G, f (σ * swap c j) := by
      rw [← sum_neg_distrib]
      refine sum_equiv (swap a b) (fun j => ?_) fun j hj => ?_
      · by_cases ja : j = a
        · subst ja; simp [ha', hb']
        by_cases jb : j = b
        · subst jb; simp [ha', hb']
        rw [swap_apply_of_ne_of_ne ja jb]
      · rw [← h a ha' b hb' ab, mul_assoc, mul_assoc, Equiv.mul_swap_eq_swap_mul, swap_apply_of_ne_of_ne (ne ha').symm (ne hb').symm]
    simp only [this, h a ha' b hb' ab]; ring

/-- **More than `a b` cards: more than `a` alike, or more than `b` that turn the sign.** -/
theorem exists_column {a : ℕ} (b : ℕ) (U : Finset (Fin N)) (V : Submodule ℝ (Perm (Fin N) → ℝ)) (ne : V ≠ ⊥) (hV : RenamesIn U V)
    (few : ∀ f ∈ V, ∀ F ⊆ U, a < #F → Alike F f → f = 0) (many : a * b < #U) :
    ∃ G ⊆ U, #G = b + 1 ∧ ∃ f ∈ V, f ≠ 0 ∧ Turns G f := by
  induction b generalizing U V with
  | zero =>
    obtain ⟨c, hc⟩ : U.Nonempty := card_pos.mp (by omega)
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨{c}, singleton_subset_iff.mpr hc, by simp, f, hf, f0, fun x hx y hy xy => absurd
      ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm) xy⟩
  | succ b ih =>
    obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨S, SU, neS, -⟩ := exists_clean (empty_subset U) hV hf (fun x hx => by simp at hx) f0
    set V₀ := V ⊓ cleansIn U S
    have free : #(U \ S) ≤ a := by
      by_contra big
      obtain ⟨g, hg, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot neS
      exact g0 (few g hg.1 (U \ S) sdiff_subset (by omega) hg.2.other)
    have size := card_sdiff_of_subset SU
    have le := card_le_card SU
    rw [Nat.mul_succ] at many
    obtain ⟨G, GS, cG, g, hg, g0, turn⟩ := ih S V₀ neS (fun h hh π hπ => ⟨hV h hh.1 π fun c hc => hπ c fun x => hc (SU x), by
        have keep : ∀ X : Finset (Fin N), S ⊆ X → X.map π.toEmbedding = X := fun X sub => by
          refine eq_of_subset_of_card_le (fun x hx => ?_) (by rw [card_map])
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
          by_contra out
          exact out ((π.injective (hπ _ fun s => out (sub s)) : π y = y).symm ▸ hy)
        have := Clean.rename hh.2 π (keep U SU)
        rwa [keep S le_rfl] at this⟩)
      (fun h hh F FS => few h hh.1 F (FS.trans SU)) (by omega)
    obtain ⟨i, hi⟩ : S.Nonempty := card_pos.mp (by omega)
    -- not all of the extensions vanish
    have sum : ∀ σ, ∑ c ∈ U \ S, (g σ - ∑ j ∈ G, g (σ * swap c j)) = (#(U \ S) + #G) * g σ := fun σ => by
      rw [sum_sub_distrib, sum_comm, sum_congr rfl fun j hj => (sum_congr rfl fun c _ => by rw [swap_comm]).trans (hg.2.mean j (GS hj) σ)]
      simp only [sum_const, nsmul_eq_mul]; ring
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp g0
    obtain ⟨c, hc, some⟩ : ∃ c ∈ U \ S, g σ - ∑ j ∈ G, g (σ * swap c j) ≠ 0 := by
      by_contra none
      push Not at none
      have := (sum σ).symm.trans (sum_eq_zero none)
      rcases mul_eq_zero.mp this with z | z
      · have : (0 : ℝ) < #G := by exact_mod_cast (by omega : 0 < #G)
        have : (0 : ℝ) ≤ #(U \ S) := Nat.cast_nonneg _
        linarith
      · exact hσ z
    have hc := mem_sdiff.mp hc
    have cG' : c ∉ G := fun x => hc.2 (GS x)
    refine ⟨insert c G, insert_subset hc.1 (GS.trans SU), by rw [card_insert_of_notMem cG', cG], _, ?_, fun z => some (congrFun z σ),
      turn.insert cG'⟩
    have : (fun σ => g σ - ∑ j ∈ G, g (σ * swap c j)) = g - ∑ j ∈ G, fun σ => g (σ * swap c j) := by funext σ; simp
    rw [this]
    exact V.sub_mem hg.1 (V.sum_mem fun j hj => hV g hg.1 _ fun x hx => swap_apply_of_ne_of_ne (fun e => hx (e ▸ hc.1))
      fun e => hx (e ▸ SU (GS hj)))

/-! ### The sign -/

/-- Multiplication by the sign of the order. -/
noncomputable def signed : (Perm (Fin N) → ℝ) ≃ₗ[ℝ] (Perm (Fin N) → ℝ) :=
  LinearEquiv.ofInvolutive
    { toFun := fun f σ => (Perm.sign σ : ℤ) * f σ
      map_add' := fun f g => by funext σ; simp [mul_add]
      map_smul' := fun c f => by funext σ; simp [mul_left_comm] }
    fun f => by funext σ; rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma signed_apply (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : signed f σ = (Perm.sign σ : ℤ) * f σ := rfl

lemma signed_signed (f : Perm (Fin N) → ℝ) : signed (signed f) = f := by
  funext σ; rw [signed_apply, signed_apply]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma Turns.signed {G : Finset (Fin N)} {f : Perm (Fin N) → ℝ} (h : Turns G f) : Alike G (signed f) := fun a ha b hb σ => by
  by_cases ab : a = b
  · subst ab; rw [swap_self]; rfl
  · rw [signed_apply, signed_apply, h a ha b hb ab, Perm.sign_mul, Perm.sign_swap ab]; push_cast; ring

/-- The products of the statistics in `V` with the sign. -/
noncomputable def signs (V : Submodule ℝ (Perm (Fin N) → ℝ)) : Submodule ℝ (Perm (Fin N) → ℝ) := V.map signed.toLinearMap

lemma signs_renames {V : Submodule ℝ (Perm (Fin N) → ℝ)} (hV : Renames V) : Renames (signs V) := by
  rintro _ ⟨f, hf, rfl⟩ π
  refine ⟨((Perm.sign π : ℤ) : ℝ) • fun σ => f (σ * π), V.smul_mem _ (hV f hf π), ?_⟩
  funext σ
  change (Perm.sign σ : ℤ) * (((Perm.sign π : ℤ) : ℝ) * f (σ * π)) = (Perm.sign (σ * π) : ℤ) * f (σ * π)
  rw [Perm.sign_mul]; push_cast; ring

lemma finrank_signs (V : Submodule ℝ (Perm (Fin N) → ℝ)) : Module.finrank ℝ (signs V) = Module.finrank ℝ V :=
  (signed.submoduleMap V).finrank_eq.symm

/-! ### Dimensions -/

/-- `a + 1` cards alike give at least `D` dimensions. -/
def Roomy (N a : ℕ) (D : ℝ) : Prop := ∀ f, a < f → f + 2 ≤ N →
  D * overlap (f + min f (N - f)) (f + min f (N - f)) (min f (N - f)) ≤ (f + min f (N - f)).choose (min f (N - f))

lemma dim_alike {a : ℕ} {D : ℝ} (room : Roomy N a D) {V : Submodule ℝ (Perm (Fin N) → ℝ)} (hV : Renames V)
    (none : ∀ S : Finset (Fin N), #S ≤ 1 → V ⊓ cleans S = ⊥) {g : Perm (Fin N) → ℝ} (hg : g ∈ V) (g0 : g ≠ 0) {F : Finset (Fin N)}
    (big : a < #F) (alike : Alike F g) : D ≤ Module.finrank ℝ V := by
  obtain ⟨S, -, ne, le⟩ := exists_clean (subset_univ F) (fun f hf π _ => hV f hf π) hg
    (fun x hx y hy => alike x (by simpa using hx) y (by simpa using hy)) g0
  obtain ⟨h, ⟨hh, cl⟩, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have two : 2 ≤ #S := by by_contra c; exact ne (none S (by omega))
  have cS : #(univ \ S) = N - #S := by rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin]
  have SN : #S ≤ N := (card_le_univ S).trans (Fintype.card_fin N).le
  set f := #(univ \ S)
  have low := room f (by omega) (by omega)
  set q := min f (N - f)
  obtain ⟨Q, QS, hq⟩ := exists_subset_card_eq (s := S) (n := q) ((min_le_right _ _).trans (by omega))
  set U := univ \ S ∪ Q
  have dis : Disjoint (univ \ S) Q := disjoint_of_subset_right QS sdiff_disjoint
  have cU : #U = f + q := by rw [card_union_of_disjoint dis, hq]
  have rest : U \ Q = univ \ S := by
    rw [union_sdiff_distrib, _root_.sdiff_self, bot_eq_empty, union_empty, sdiff_eq_self_of_disjoint dis]
  have clean : h ∈ V ⊓ cleansIn U Q := ⟨hh, fun a ha b hb => cl.other a (rest ▸ ha) b (rest ▸ hb),
    fun i hi σ => by rw [rest]; exact cl.mean i (QS hi) σ⟩
  have mul := copies_space (V := V) (subset_union_right : Q ⊆ U) (V₀ := V ⊓ cleansIn U Q) inf_le_right fun f hf π _ => hV f hf.1 π
  rw [cU, hq] at mul
  have one : (1 : ℝ) ≤ Module.finrank ℝ (V ⊓ cleansIn U Q : Submodule ℝ _) := by
    exact_mod_cast Submodule.one_le_finrank_iff.mpr fun z => h0 ((Submodule.mem_bot ℝ).mp (z ▸ clean))
  have pos : 0 < overlap (f + q) (f + q) q := by
    refine lt_of_lt_of_le one_pos (le_trans (le_of_eq ?_) (single_le_sum (f := fun j =>
      (q.choose j * (f + q - q).choose j : ℝ) / (f + q - q).choose j ^ 2) (fun _ _ => by positivity) (mem_range.mpr (Nat.succ_pos _))))
    simp
  refine le_of_mul_le_mul_right (low.trans (le_trans ?_ mul)) pos
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) one

/-- **A space closed under renaming has at least `D` dimensions**, unless it or its product with the sign has a statistic of at most one card. -/
theorem dim_big {a : ℕ} {D : ℝ} (room : Roomy N a D) (many : a * a < N) {V : Submodule ℝ (Perm (Fin N) → ℝ)} (hV : Renames V) (ne : V ≠ ⊥)
    (none : ∀ S : Finset (Fin N), #S ≤ 1 → V ⊓ cleans S = ⊥) (none' : ∀ S : Finset (Fin N), #S ≤ 1 → signs V ⊓ cleans S = ⊥) :
    D ≤ Module.finrank ℝ V := by
  by_cases sym : ∀ f ∈ V, ∀ F ⊆ (univ : Finset (Fin N)), a < #F → Alike F f → f = 0
  · obtain ⟨G, -, cG, f, hf, f0, turn⟩ := exists_column a univ V ne (fun f hf π _ => hV f hf π) sym (by simpa using many)
    rw [← finrank_signs]
    exact dim_alike room (signs_renames hV) none' ⟨f, hf, rfl⟩ (fun z => f0 (signed.map_eq_zero_iff.mp z)) (by omega : a < #G) turn.signed
  · push Not at sym
    obtain ⟨f, hf, F, -, big, alike, f0⟩ := sym
    exact dim_alike room hV none hf f0 big alike

end Shufflemath.HumanTime
