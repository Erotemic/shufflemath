module

public import Shufflemath.HumanTime.Draws
public import Shufflemath.HumanTime.FewCuts
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section

/-!
# Total variation for ordered draws

Positions are fixed before the shuffle and may be nonconsecutive.
Every injective tuple under the uniform deck has the same number of
completions. This permits a support test without any full-deck TV premise.
-/

namespace Shufflemath.HumanTime

open Equiv Finset
open scoped Classical

variable {n k l m : ℕ} {J : Fin k ↪ Fin n}

def observe (J : Fin k ↪ Fin n) (L : List ℕ) (i : Fin k) : ℕ :=
  L[(J i).val]?.getD n

@[simp] lemma observe_deck (J : Fin k ↪ Fin n) (σ : Perm (Fin n)) (i : Fin k) :
    observe J (deck σ) i = (σ (J i)).val := by simp [observe,deck]

private lemma extend_draw (a b : Fin k ↪ Fin n) : ∃ τ : Perm (Fin n), ∀ i, τ (a i) = b i := by
  let e := a.toEquivRange.symm.trans b.toEquivRange
  refine ⟨e.extendSubtype,fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change (b.toEquivRange (a.toEquivRange.symm (a.toEquivRange i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma card_draw (J a : Fin k ↪ Fin n) :
    n.descFactorial k * #{σ : Perm (Fin n) | J.trans σ.toEmbedding = a} = n.factorial := by
  have same (b : Fin k ↪ Fin n) :
      #{σ : Perm (Fin n) | J.trans σ.toEmbedding = b} =
      #{σ : Perm (Fin n) | J.trans σ.toEmbedding = a} := by
    obtain ⟨τ,hτ⟩ := extend_draw b a
    refine card_bij (fun σ _ => τ * σ) ?_ (fun _ _ _ _ => mul_left_cancel) ?_
    · intro σ h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      ext i : 1
      change τ (σ (J i)) = a i
      exact (congrArg τ (DFunLike.congr_fun (mem_filter.mp h).2 i)).trans (hτ i)
    · intro σ h
      refine ⟨τ⁻¹ * σ,mem_filter.mpr ⟨mem_univ _,?_⟩,by simp⟩
      ext i : 1
      change τ.symm (σ (J i)) = b i
      exact τ.symm_apply_eq.mpr ((DFunLike.congr_fun (mem_filter.mp h).2 i).trans (hτ i).symm)
  have eq := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n)))) (t := univ)
    (f := fun σ => J.trans σ.toEmbedding) (by simp)
  simpa [same,Fintype.card_perm,Fintype.card_embedding_eq] using eq.symm

private lemma card_draw_le (J : Fin k ↪ Fin n) (v : Fin k → ℕ) :
    n.descFactorial k * #{σ : Perm (Fin n) | observe J (deck σ) = v} ≤ n.factorial := by
  by_cases hv : ∃ σ : Perm (Fin n), observe J (deck σ) = v
  · obtain ⟨τ,rfl⟩ := hv
    refine le_trans ?_ (card_draw J (J.trans τ.toEmbedding)).le
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro σ h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    ext i : 1
    exact Fin.ext (by simpa using congrFun (mem_filter.mp h).2 i)
  · push Not at hv
    simp [hv]

variable {ι : Type*} {T : ((ι → List ℕ) → ℝ) → ℝ} {r' : ι} {ε : ℝ}

/-- TV at most ε on the ordered draw alone, expressed by the event test. -/
def DrawsWithin (T : ((ι → List ℕ) → ℝ) → ℝ) (r' : ι) (J : Fin k ↪ Fin n) (ε : ℝ) :=
  ∀ E : (Fin k → ℕ) → Prop, ∀ [DecidablePred E],
    T (fun S => if E (observe J (S r')) then 1 else 0) ≤ share n (fun L => E (observe J L)) + ε

lemma DrawsWithin.select (h : DrawsWithin T r' J ε) (I : Fin l ↪ Fin k) :
    DrawsWithin T r' (I.trans J) ε := fun E _ => h (fun v => E (v ∘ I))

variable [DecidableEq ι] [Fintype ι] {D : ι → List (Option ℕ)} {as : Script ι} {r : ι}

lemma Script.Plays.drawsWithin (h : as.Plays m n r r') (H : Handled n r as T)
    (tv : lawTV n T r' ≤ ε) (J : Fin k ↪ Fin n) : DrawsWithin T r' J ε :=
  fun E _ => ((H.isLaw h.legal).event_le h.ends (fun L => E (observe J L))).trans
    (add_le_add_right tv _)

theorem DrawsWithin.support (h : DrawsWithin T r' J ε) (L : IsLaw n T D)
    (A : Finset (Fin k → ℕ)) (sure : Never T fun S => observe J (S r') ∉ A) :
    (1-ε) * n.descFactorial k ≤ (A.card : ℝ) := by
  let f := fun σ : Perm (Fin n) => observe J (deck σ)
  let B := univ.filter fun σ => f σ ∈ A
  have count : n.descFactorial k * B.card ≤ A.card * n.factorial := by
    rw [card_eq_sum_card_fiberwise (s := B) (f := f) (t := A) (fun _ h => (mem_filter.mp h).2),mul_sum]
    refine le_trans (b := ∑ _v ∈ A, n.factorial) (sum_le_sum fun v _ => ?_) (by simp)
    refine le_trans ?_ (card_draw_le J v)
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have ev := h (fun v => v ∈ A)
  have e : T (fun S => if observe J (S r') ∈ A then 1 else 0) = 1 := by
    simpa using Never.compl L sure
  rw [e] at ev
  have pos : 0 < (n.factorial : ℝ) := by positivity
  have low : (1-ε) * n.factorial ≤ (B.card : ℝ) := (le_div_iff₀ pos).mp (by
    change 1 ≤ (B.card : ℝ) / n.factorial + ε at ev
    linarith)
  apply le_of_mul_le_mul_right _ pos
  rw [mul_right_comm, mul_comm _ (n.descFactorial k : ℝ)]
  exact (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)).trans (by exact_mod_cast count)


/-- One representative per distinct draw among the given outcomes. -/
theorem DrawsWithin.representatives {Ω : Type*} (h : DrawsWithin T r' J ε)
    (L : IsLaw n T D) (f : Ω → Fin k → ℕ) (fin : (Set.range f).Finite)
    (sure : Never T fun S => observe J (S r') ∉ Set.range f) :
    ∃ F : Finset Ω, Set.InjOn f F ∧ (1-ε) * n.descFactorial k ≤ (F.card : ℝ) := by
  obtain ⟨F,_,inj,eq⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := f) Set.univ fin.toFinset (by simp [Set.SurjOn])
  refine ⟨F,inj,?_⟩
  rw [← card_image_of_injOn inj,eq]
  exact h.support L _ (by simpa using sure)

lemma DrawsWithin.place (h : DrawsWithin T r' J ε) (L : IsLaw n T D)
    (i : Fin k) (A : Multiset ℕ) (sure : Never T fun S => observe J (S r') i ∉ A) :
    (1-ε) * n ≤ (A.card : ℝ) := by
  let one : Fin 1 ↪ Fin k := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let B := A.toFinset.image fun a (_ : Fin 1) => a
  have ok : Never T fun S => observe (one.trans J) (S r') ∉ B := by
    refine Never.mono L sure ?_
    intro S _ missing mem
    exact missing (mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr mem,rfl⟩)
  have low := (h.select one).support L B ok
  rw [Nat.descFactorial_one] at low
  exact low.trans (by exact_mod_cast (card_image_le.trans (Multiset.toFinset_card_le A) : B.card ≤ _))


/-- Coin support is specific to ideal riffles. -/
theorem Script.Plays.draw_support (h : as.Plays m n r r')
    (tv : DrawsWithin (fun f => as.expect f (newDeck n r)) r' J ε) :
    (1-ε) * n.descFactorial k ≤ (2 : ℝ) ^ as.total Action.coinCount (newView n r) := by
  obtain ⟨A,hA,card,one⟩ := support_total h.legal
  have L := isLaw h.legal
  have rare : Never (fun f => as.expect f (newDeck n r)) (fun S => S ∉ A) := by
    unfold Never
    apply add_right_cancel (b := (1 : ℝ))
    rw [zero_add]
    conv_lhs => rhs; rw [← one]
    rw [← L.add]
    exact (L.congr fun S _ => by by_cases c : S ∈ A <;> simp [c]).trans L.one
  let B := hA.toFinset.image fun S => observe J (S r')
  have le : B.card ≤ A.ncard := by
    rw [Set.ncard_eq_toFinset_card _ hA]; exact card_image_le
  refine (tv.support L B (Never.mono L rare ?_)).trans (by exact_mod_cast le.trans card)
  intro S _ miss mem
  exact miss (mem_image_of_mem _ (hA.mem_toFinset.mpr mem))

end Shufflemath.HumanTime
