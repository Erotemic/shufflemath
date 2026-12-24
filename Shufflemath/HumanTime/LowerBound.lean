module

public import Shufflemath.HumanTime.Potential

@[expose] public section

/-!
# The charged-cuts lower bound, for every legal script

`Script.Plays.bits`: if a legal script brings `n` cards within `ε` of uniform then,
for every charge `K` per cut,

  `2 ^ (K (n-1)) ≤ (1 + (2 ^ K - 1) (1/n + ε)) ^ (n-1) * 2 ^ (gaps + K * cuts)`,

where a riffle of `s` cards contributes `s - 1` to `gaps`.  Moreover
`cuts ≥ (n-1)/cap` and `stacks = cuts`, and `Script.Plays.support` counts reachable
decks.  `Mixing.lean` has the stronger count of cuts, `Headline.lean` the prices.
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Function

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

/-! ### Uniform decks -/

section uniform

open Finset Equiv

lemma card_two_values {a b x y x₀ y₀ : Fin n} (h : x ≠ y) (h₀ : x₀ ≠ y₀) :
    #{σ : Perm (Fin n) | σ a = x ∧ σ b = y} = #{σ : Perm (Fin n) | σ a = x₀ ∧ σ b = y₀} := by
  obtain ⟨τ, hx, hy⟩ : ∃ τ : Perm (Fin n), τ x = x₀ ∧ τ y = y₀ := by
    refine ⟨swap (swap x x₀ y) y₀ * swap x x₀, ?_, by simp⟩
    have : swap x x₀ y ≠ x₀ := fun e => h.symm ((swap x x₀).injective (by simpa using e))
    simp [swap_apply_of_ne_of_ne this.symm h₀]
  refine card_bij (fun σ _ => τ * σ) ?_ (fun _ _ _ _ => mul_left_cancel) ?_
  · rintro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    simp [hσ.1, hσ.2, hx, hy]
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ
    exact ⟨τ⁻¹ * σ, by simp [hσ.1, hσ.2, ← hx, ← hy], by simp⟩

lemma card_value (a c : Fin n) : n * #{σ : Perm (Fin n) | σ a = c} = n.factorial := by
  have same : ∀ x, #{σ : Perm (Fin n) | σ a = x} = #{σ : Perm (Fin n) | σ a = c} := fun x =>
    card_bij (fun σ _ => swap x c * σ) (by simp +contextual)
      (fun _ _ _ _ => mul_left_cancel) fun σ hσ =>
        ⟨swap x c * σ, by simp_all, by simp [← mul_assoc]⟩
  have := card_eq_sum_card_fiberwise (s := (univ : Finset (Perm (Fin n)))) (t := univ)
    (f := fun σ => σ a) (by simp)
  simpa [same, Fintype.card_perm] using this.symm

lemma card_two {m : ℕ} {a b x y : Fin (m + 2)} (hab : a ≠ b) (hxy : x ≠ y) :
    #{σ : Perm (Fin (m + 2)) | σ a = x ∧ σ b = y} = m.factorial := by
  have value : (m + 1) * #{σ : Perm (Fin (m + 2)) | σ a = x ∧ σ b = y} =
      #{σ : Perm (Fin (m + 2)) | σ a = x} := by
    rw [card_eq_sum_card_fiberwise (s := {σ : Perm (Fin (m + 2)) | σ a = x})
      (t := univ.erase x) (f := fun σ => σ b)]
    · simp only [filter_filter]
      rw [sum_congr rfl fun z hz => card_two_values (ne_of_mem_erase hz).symm hxy]
      simp
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      simp only [coe_erase, coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      exact fun h => hab (σ.injective (hσ.trans h.symm))
  have := card_value a x
  rw [← value, Nat.factorial_succ, Nat.factorial_succ] at this
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (m + 2) * (m + 1)) (by linarith)

/-- A uniform deck has the original successor at a given gap with probability `1/n`. -/
lemma card_adjacent {a b : Fin n} (hab : a ≠ b) :
    n * #{σ : Perm (Fin n) | (σ b : ℕ) = σ a + 1} = n.factorial := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by
    have := a.isLt; have := b.isLt; have := Fin.val_ne_of_ne hab; omega⟩
  have total : #{σ : Perm (Fin (m + 2)) | (σ b : ℕ) = σ a + 1} = (m + 1) * m.factorial := by
    rw [card_eq_sum_card_fiberwise (t := univ.image Fin.castSucc) (f := fun σ => σ a)]
    · rw [sum_image fun _ _ _ _ h => Fin.castSucc_injective _ h,
        sum_congr rfl fun x _ => ?_, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      rw [filter_filter, ← card_two hab (Fin.castSucc_lt_succ (i := x)).ne]
      congr 1; ext σ
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      omega
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨⟨σ a, by have := (σ b).isLt; omega⟩, rfl⟩
  rw [total, Nat.factorial_succ, Nat.factorial_succ]

end uniform

/-! ### Events at the end of a script -/

omit [Fintype ι] in
lemma onePile_same {α : Type*} (r : ι) (l : List α) : onePile r l r = l := by simp [onePile]

omit [Fintype ι] in
lemma onePile_other {α : Type*} {r i : ι} (h : i ≠ r) (l : List α) : onePile r l i = [] := by
  simp [onePile, h]

lemma sum_onePile {M : Type*} [AddCommMonoid M] {α : Type*} (r : ι) (l : List α)
    (f : List α → M) (h : f [] = 0) : ∑ i, f (onePile r l i) = f l := by
  rw [Finset.sum_eq_single r (fun i _ hi => by rw [onePile_other hi, h]) (by simp), onePile_same]

lemma fits_start (n : ℕ) (r : ι) :
    Fits n (newDeck n r) (newView n r) where
  known i := by
    by_cases h : i = r
    · subst h
      simp only [onePile_same, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ y hy => Option.some.inj hy
    · simp [onePile_other h]
  cards := (sum_onePile r (List.range n) (fun l => (l : Multiset ℕ)) rfl).trans rfl

/-- A list of `0, ..., n-1` in some order is a deck. -/
lemma exists_deck {l : List ℕ} (h : l.Perm (List.range n)) :
    ∃ σ : Equiv.Perm (Fin n), l = deck σ := by
  have hl : l.length = n := by simpa using h.length_eq
  have hlt : ∀ k : Fin n, l[k]'(by omega) < n := fun k =>
    List.mem_range.mp (h.mem_iff.mp (List.getElem_mem _))
  have inj : Injective fun k : Fin n => (⟨l[k]'(by omega), hlt k⟩ : Fin n) := by
    intro a b hab
    have := (h.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp (Fin.mk.inj_iff.mp hab)
    exact Fin.ext this
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), ?_⟩
  apply List.ext_getElem <;> simp [deck, hl]

lemma deck_injective : Injective (deck : Equiv.Perm (Fin n) → List ℕ) := fun σ τ h => by
  ext k
  exact congrFun (List.ofFn_injective h) k

section play

variable {as : Script ι} {r r' : ι}

/-- The law of the state after a legal script. -/
lemma isLaw (h : as.Legal cap (newView n r)) :
    IsLaw n (fun f => as.expect f (newDeck n r))
      (as.view (newView n r)) := by
  induction as using List.reverseRecOn with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, fun f g h => h _ (fits_start n r)⟩
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    rw [Script.view_snoc]
    simpa only [Script.expect_snoc] using (ih h.1).step h.2

variable (h : as.Plays cap n r r')
include h

lemma Script.Plays.fits_deck {S : ι → List ℕ}
    (hS : Fits n S (as.view (newView n r))) :
    ∃ σ : Equiv.Perm (Fin n), S = onePile r' (deck σ) := by
  have empty : ∀ i ≠ r', S i = [] := fun i hi => by simpa [h.ends i hi] using hS.length i
  have e : S = onePile r' (S r') := by
    ext1 i
    by_cases hi : i = r'
    · subst hi; rw [onePile_same]
    · rw [onePile_other hi, empty i hi]
  have hc : ((S r' : List ℕ) : Multiset ℕ) = Multiset.range n := by
    rw [← hS.cards]
    exact (sum_onePile r' _ (fun l => (l : Multiset ℕ)) rfl).symm.trans (by rw [← e])
  obtain ⟨σ, hσ⟩ := exists_deck (Multiset.coe_eq_coe.mp hc)
  exact ⟨σ, by rw [← hσ]; exact e⟩

lemma Script.Plays.expect_eq_sum (f : List ℕ → ℝ) :
    as.expect (fun S => f (S r')) (newDeck n r) =
      ∑ σ : Equiv.Perm (Fin n), as.prob r r' σ * f (deck σ) := by
  classical
  have L := isLaw h.legal
  simp only [Script.prob, mul_comm _ (f _), ← L.mul, ← L.sum]
  refine L.congr fun S hS => ?_
  obtain ⟨σ, rfl⟩ := h.fits_deck hS
  rw [Finset.sum_eq_single σ]
  · simp [onePile_same]
  · intro τ _ hτ
    rw [ite_eq_right, mul_zero]
    intro e
    exact hτ (deck_injective (by simpa [onePile_same] using (congrFun e r').symm))
  · simp

lemma Script.Plays.sum_prob_sub :
    ∑ σ : Equiv.Perm (Fin n), (as.prob r r' σ - 1 / n.factorial) = 0 := by
  have one := h.expect_eq_sum fun _ => 1
  rw [(isLaw h.legal).one] at one
  simp only [mul_one] at one
  rw [Finset.sum_sub_distrib, ← one]
  simp [Fintype.card_perm, Nat.factorial_ne_zero]

/-- An event cannot be likelier than under uniform by more than the TV distance. -/
lemma Script.Plays.event_le (E : List ℕ → Prop) [DecidablePred E] :
    as.expect (fun S => if E (S r') then 1 else 0) (newDeck n r) ≤
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => E (deck σ)).card / n.factorial
        + as.tv n r r' := by
  rw [h.expect_eq_sum fun l => if E l then 1 else 0]
  have key : ∀ σ : Equiv.Perm (Fin n), as.prob r r' σ * (if E (deck σ) then 1 else 0) ≤
      (if E (deck σ) then 1 else 0) * (1 / n.factorial) +
        (|as.prob r r' σ - 1 / n.factorial| + (as.prob r r' σ - 1 / n.factorial)) / 2 := by
    intro σ
    have h1 := neg_abs_le (as.prob r r' σ - 1 / n.factorial)
    have h2 := le_abs_self (as.prob r r' σ - 1 / n.factorial)
    split <;> linarith
  refine (Finset.sum_le_sum fun σ _ => key σ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, ← Finset.sum_div,
    Finset.sum_add_distrib, h.sum_prob_sub, Script.tv]
  ring

/-- Conversely, if no event is much rarer than under uniform, the TV distance is small. -/
lemma Script.Plays.tv_le {δ : ℝ} (hδ : ∀ (E : List ℕ → Prop) [DecidablePred E],
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => E (deck σ)).card / n.factorial - δ ≤
      as.expect (fun S => if E (S r') then 1 else 0) (newDeck n r)) : as.tv n r r' ≤ δ := by
  classical
  set E : List ℕ → Prop := fun l => ∃ σ, l = deck σ ∧ as.prob r r' σ < 1 / n.factorial
  have hE : ∀ σ : Equiv.Perm (Fin n), E (deck σ) ↔ as.prob r r' σ < 1 / n.factorial := fun σ =>
    ⟨fun ⟨τ, e, hτ⟩ => deck_injective e ▸ hτ, fun hσ => ⟨σ, rfl, hσ⟩⟩
  have := hδ E
  rw [h.expect_eq_sum fun l => if E l then 1 else 0, sub_le_iff_le_add'] at this
  have key : ∀ σ : Equiv.Perm (Fin n), (if E (deck σ) then 1 else 0) * (1 / n.factorial : ℝ) =
      as.prob r r' σ * (if E (deck σ) then 1 else 0) +
        (|as.prob r r' σ - 1 / n.factorial| - (as.prob r r' σ - 1 / n.factorial)) / 2 := by
    intro σ
    by_cases hσ : as.prob r r' σ < 1 / n.factorial
    · rw [ite_eq_left ((hE σ).mpr hσ), abs_of_neg (sub_neg.mpr hσ)]; ring
    · rw [ite_eq_right (mt (hE σ).mp hσ), abs_of_nonneg (sub_nonneg.mpr (not_lt.mp hσ))]; ring
  have total := Finset.sum_congr rfl fun σ (_ : σ ∈ Finset.univ) => key σ
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, ← Finset.sum_div,
    Finset.sum_sub_distrib, h.sum_prob_sub, sub_zero, mul_one_div] at total
  rw [Script.tv]; linarith

lemma Script.Plays.length : (as.view (newView n r) r').length = n := by
  have L := isLaw h.legal
  by_contra hne
  have : ∀ S, Fits n S (as.view (newView n r)) → False := by
    intro S hS
    obtain ⟨σ, rfl⟩ := h.fits_deck hS
    exact hne (by rw [← hS.length]; simp [onePile_same, deck])
  have := L.mono (fun _ => 1) (fun _ => 0) fun S hS => (this S hS).elim
  rw [L.one, L.zero] at this
  norm_num at this

lemma Script.Plays.gap_le {g : ℕ} (hg : g + 1 < n) :
    gapProb (fun f => as.expect f (newDeck n r)) r' g ≤ 1 / n + as.tv n r r' := by
  classical
  refine (h.event_le fun l => Adj l g).trans (add_le_add_left (le_of_eq ?_) _)
  have e : ∀ σ : Equiv.Perm (Fin n), Adj (deck σ) g ↔
      (σ ⟨g + 1, hg⟩ : ℕ) = σ ⟨g, by omega⟩ + 1 := by
    intro σ
    simp only [Adj, deck, List.getElem?_ofFn, hg, (Nat.lt_succ_self g).trans hg, dite_true,
      Option.some.injEq, exists_eq_left']
  simp only [e]
  have := card_adjacent (n := n) (a := ⟨g, by omega⟩) (b := ⟨g + 1, hg⟩) (by simp)
  have hn : (n : ℝ) ≠ 0 := by norm_cast; omega
  rw [div_eq_div_iff (by positivity) hn, ← this]
  push_cast; ring

/-- Every card gets riffled: a card at a known position betrays the deck. -/
lemma Script.Plays.none_known (hε : 1 / n + as.tv n r r' < 1) :
    known (as.view (newView n r) r') = 0 := by
  classical
  have L := isLaw h.legal
  rw [known, List.countP_eq_zero]
  intro o ho hs
  obtain ⟨c, rfl⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨p, hp, hpc⟩ := List.getElem_of_mem ho
  have hpn : p < n := h.length ▸ hp
  have sure : as.expect (fun S => if (S r')[p]? = some c then 1 else 0)
      (newDeck n r) = 1 := by
    refine (L.congr fun S hS => ?_).trans L.one
    have hp' : p < (S r').length := by rw [hS.length]; exact hp
    have := (hS.known r').get hp' hp c (by simpa using hpc)
    rw [ite_eq_left]
    rw [List.getElem?_eq_getElem hp', ← this]; rfl
  have := h.event_le fun l => l[p]? = some c
  rw [sure] at this
  have hn : (0 : ℝ) < n := by norm_cast; omega
  have hf : (0 : ℝ) < n.factorial := by positivity
  refine absurd (this.trans (add_le_add_left ?_ _)) (not_le.mpr hε)
  rw [div_le_div_iff₀ hf hn]
  by_cases hc : c < n
  · have e : ∀ σ : Equiv.Perm (Fin n), (deck σ)[p]? = some c ↔ σ ⟨p, hpn⟩ = ⟨c, hc⟩ := by
      intro σ; simp [deck, hpn, Fin.ext_iff]
    simp only [e]
    have := card_value (n := n) ⟨p, hpn⟩ ⟨c, hc⟩
    rw [one_mul, mul_comm]; exact_mod_cast this.le
  · have e : ∀ σ : Equiv.Perm (Fin n), ¬ (deck σ)[p]? = some c := by
      intro σ hσ
      simp [deck, hpn] at hσ
      have := (σ ⟨p, hpn⟩).isLt
      omega
    simp [e]

end play

/-! ### Along the script -/

section accounts

variable {as : Script ι} {r r' : ι}

lemma potential_total {z : ℝ} (hz : 0 ≤ z) (h : as.Legal cap (newView n r)) :
    (n - 1 : ℕ) * Real.log (1 + z) ≤
      potential z (fun f => as.expect f (newDeck n r)) (as.view (newView n r)) +
        as.total Action.gapCount (newView n r) * Real.log 2 + as.total Action.cutCount (newView n r) * Real.log (1 + z) := by
  induction as using List.reverseRecOn with
  | nil =>
    have sure : ∀ g ∈ Finset.range (n - 1),
        gapProb (fun f => Script.expect [] f (newDeck n r)) r g = 1 := by
      intro g hg
      have hg := Finset.mem_range.mp hg
      simp only [gapProb, Script.expect]
      rw [ite_eq_left]
      rw [newDeck, onePile_same]
      exact ⟨g, List.getElem?_range (by omega), List.getElem?_range (by omega)⟩
    have : potential z (fun f => Script.expect [] f (newDeck n r)) (newView n r) =
        (n - 1 : ℕ) * Real.log (1 + z) := by
      rw [potential, Finset.sum_eq_single r (fun i _ hi => by simp [onePile_other hi, pilePot])
        (by simp), newView, onePile_same, pilePot]
      simp only [List.length_map, List.length_range]
      rw [Finset.sum_congr rfl fun g hg => by rw [sure g hg]]
      simp
    simp only [Script.view, Script.total, Nat.cast_zero, zero_mul, add_zero, this, le_refl]
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    have L := isLaw h.1
    have ih := ih h.1
    simp only [Script.total_snoc, Script.view_snoc, Script.expect_snoc]
    push_cast
    cases a with
    | riffle i =>
      have := potential_riffle hz L h.2.1
      simp only [Action.gapCount, Action.cutCount, Nat.cast_zero, add_zero]
      linarith
    | cut i j k =>
      obtain ⟨hij, hj, hk, hk'⟩ := h.2
      have := potential_cut hz L hij hj hk hk'
      simp only [Action.gapCount, Action.cutCount, Nat.cast_zero, Nat.cast_one, add_zero]
      linarith
    | stack i j =>
      have := potential_stack hz L h.2.1 h.2.2.1
      simp only [Action.gapCount, Action.cutCount, Nat.cast_zero, add_zero]
      linarith

/-- At most `2 ^ coins` states are reachable. -/
lemma support_total (h : as.Legal cap (newView n r)) :
    ∃ A : Set (ι → List ℕ), A.Finite ∧ A.ncard ≤ 2 ^ as.total Action.coinCount (newView n r) ∧
      as.expect (A.indicator fun _ => 1) (newDeck n r) = 1 := by
  induction as using List.reverseRecOn with
  | nil => exact ⟨{newDeck n r}, Set.finite_singleton _, by simp [Script.total], by simp [Script.expect]⟩
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    obtain ⟨A, hA, card, one⟩ := ih h.1
    obtain ⟨B, hB, card', one'⟩ := support_step (isLaw h.1) h.2 hA one
    refine ⟨B, hB, card'.trans ?_, by rwa [Script.expect_snoc]⟩
    rw [Script.total_snoc, pow_add]
    exact Nat.mul_le_mul_right _ card

lemma needed_total (hc : 0 < cap) (h : as.Legal cap (newView n r)) :
    (n - 1) / cap ≤ needed cap (as.view (newView n r)) + as.total Action.cutCount (newView n r) := by
  induction as using List.reverseRecOn with
  | nil =>
    rw [Script.view, needed, sum_onePile r _ (fun l => (known l - 1) / cap) (by simp [known])]
    simp [known, Script.total, List.countP_map, Function.comp_def]
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    have := ih h.1
    have := needed_step hc h.2
    simp only [Script.total_snoc, Script.view_snoc]
    omega

lemma live_total (hn : 0 < n) (h : as.Legal cap (newView n r)) :
    live (as.view (newView n r)) + as.total Action.stackCount (newView n r) = 1 + as.total Action.cutCount (newView n r) := by
  induction as using List.reverseRecOn with
  | nil =>
    rw [Script.view, live, sum_onePile r _ alive (by simp [alive])]
    simp [alive, Script.total]; omega
  | append_singleton as a ih =>
    rw [Script.legal_snoc] at h
    have := ih h.1
    have := live_step h.2
    simp only [Script.total_snoc, Script.view_snoc]
    omega

variable (h : as.Plays cap n r r')
include h

/-- Every card must be riffled, so a pile over the cap forces cuts. -/
theorem Script.Plays.cuts_ge (hc : 0 < cap) (hε : 1 / n + as.tv n r r' < 1) :
    (n - 1) / cap ≤ as.total Action.cutCount (newView n r) := by
  have := needed_total hc h.legal
  have zero : needed cap (as.view (newView n r)) = 0 := Finset.sum_eq_zero fun i _ => by
    by_cases hi : i = r'
    · subst hi; simp [h.none_known hε]
    · simp [h.ends i hi, known]
  omega

theorem Script.Plays.stacks_eq (hn : 0 < n) :
    as.total Action.stackCount (newView n r) = as.total Action.cutCount (newView n r) := by
  have := live_total hn h.legal
  have one : live (as.view (newView n r)) = 1 := by
    rw [live, Finset.sum_eq_single r' (fun i _ hi => by simp [h.ends i hi, alive]) (by simp),
      alive, h.length]
    omega
  omega

/-- **Charged cuts.**  Passes and cuts must pay for every original adjacency. -/
theorem Script.Plays.bits (hn : 0 < n) {ε : ℝ} (hε : as.tv n r r' ≤ ε) (K : ℕ) :
    (2 : ℝ) ^ (K * (n - 1)) ≤ (1 + (2 ^ K - 1) * (1 / n + ε)) ^ (n - 1) *
      2 ^ (as.total Action.gapCount (newView n r) + K * as.total Action.cutCount (newView n r)) := by
  have hz : (0 : ℝ) ≤ 2 ^ K - 1 := sub_nonneg.mpr (one_le_pow₀ one_le_two)
  have L := isLaw h.legal
  have tv0 : 0 ≤ as.tv n r r' := by unfold Script.tv; positivity
  have q : 0 < 1 + (2 ^ K - 1) * (1 / n + ε) := by
    have : (0 : ℝ) ≤ 1 / n + ε := by have := tv0.trans hε; positivity
    nlinarith [mul_nonneg hz this]
  have main := potential_total hz h.legal
  have final : potential (2 ^ K - 1) (fun f => as.expect f (newDeck n r))
      (as.view (newView n r)) ≤ (n - 1 : ℕ) * Real.log (1 + (2 ^ K - 1) * (1 / n + ε)) := by
    rw [potential, Finset.sum_eq_single r' (fun i _ hi => by simp [h.ends i hi, pilePot])
      (by simp), h.length, pilePot]
    refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + (2 ^ K - 1) * (1 / n + ε)))
      fun g hg => ?_).trans (by simp)
    have := h.gap_le (g := g) (by have := Finset.mem_range.mp hg; omega)
    refine Real.log_le_log (by nlinarith [mul_nonneg hz (gapProb_nonneg L r' g)]) ?_
    gcongr; linarith
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  rw [show 1 + ((2 : ℝ) ^ K - 1) = 2 ^ K by ring, Real.log_pow] at main
  push_cast at main ⊢
  linarith

/-- **Support.**  The reachable decks must cover all but `ε` of the `n!` decks. -/
theorem Script.Plays.support {ε : ℝ} (hε : as.tv n r r' ≤ ε) :
    (1 - ε) * n.factorial ≤ 2 ^ as.total Action.coinCount (newView n r) := by
  classical
  obtain ⟨A, hA, card, one⟩ := support_total h.legal
  have L := isLaw h.legal
  have ev := h.event_le fun l => onePile r' l ∈ A
  have : as.expect (fun S => if onePile r' (S r') ∈ A then 1 else 0) (newDeck n r) = 1 := by
    refine (L.congr fun S hS => ?_).trans one
    obtain ⟨σ, rfl⟩ := h.fits_deck hS
    rw [onePile_same, Set.indicator_apply]
  rw [this] at ev
  have inj : Set.InjOn (fun σ : Equiv.Perm (Fin n) => onePile r' (deck σ))
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => onePile r' (deck σ) ∈ A) :=
    fun σ _ τ _ e => deck_injective (by simpa [onePile_same] using congrFun e r')
  have count : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => onePile r' (deck σ) ∈ A).card ≤
      2 ^ as.total Action.coinCount (newView n r) := by
    refine le_trans ?_ card
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn _ (fun σ hσ => by simpa using hσ) inj hA
  have count' : ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => onePile r' (deck σ) ∈ A).card : ℝ) ≤
      2 ^ as.total Action.coinCount (newView n r) := by exact_mod_cast count
  have hf : (0 : ℝ) < n.factorial := by positivity
  have := ev.trans (add_le_add (div_le_div_of_nonneg_right count' hf.le) hε)
  rw [← sub_le_iff_le_add, le_div_iff₀ hf] at this
  exact this

end accounts

end Shufflemath.HumanTime
