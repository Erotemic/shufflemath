module

public import Shufflemath.HumanTime.Headline
public import Shufflemath.HumanTime.RestingPile

@[expose] public section

/-!
# A shuffle that provably works

`restingScript m r₀ r₁ r₂` shuffles `m + 4` cards: keep two cards aside, riffle the
other `m + 2` cards `r₀`, `r₁`, `r₂` times, and swap the two resting cards for the
bottom two of the big pile between these phases.  `resting_tv_le` bounds its
distance from uniform; `fifty_two` prices it at 52 cards.
-/

namespace Shufflemath.HumanTime

open Equiv Finset FiniteDeck

variable {ι : Type*} [DecidableEq ι] {m : ℕ}

/-! ### Scripts, piece by piece -/

lemma Script.expect_append (as bs : Script ι) (f : (ι → List ℕ) → ℝ) :
    Script.expect (as ++ bs) f = Script.expect as (Script.expect bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Script.expect, ih]

lemma Script.expect_mem (as : Script ι) {f : (ι → List ℕ) → ℝ} (h0 : ∀ S, 0 ≤ f S)
    (h1 : ∀ S, f S ≤ 1) (S : ι → List ℕ) : 0 ≤ as.expect f S ∧ as.expect f S ≤ 1 := by
  induction as generalizing S with
  | nil => exact ⟨h0 S, h1 S⟩
  | cons a as ih =>
    cases a with
    | riffle i =>
      constructor
      · exact (coin_const _ 0).ge.trans (coin_mono fun w _ => (ih _).1)
      · exact (coin_mono fun w _ => (ih _).2).trans (coin_const _ 1).le
    | cut i j k => exact ih _
    | stack i j => exact ih _

lemma avg_mono {s : ℕ} {g g' : Perm (Fin s) → ℝ} (h : ∀ σ, g σ ≤ g' σ) : avg g ≤ avg g' :=
  div_le_div_of_nonneg_right (sum_le_sum fun σ _ => h σ) (by positivity)

lemma avg_sub_const {s : ℕ} (g : Perm (Fin s) → ℝ) (c : ℝ) :
    avg (fun σ => g σ - c) = avg g - c := by
  have : (s.factorial : ℝ) ≠ 0 := by positivity
  simp [avg, sum_sub_distrib, Fintype.card_perm, sub_div, this]

/-! ### The two piles -/

/-- Pile `a` holds the big pile and pile `b` the resting cards of `u`. -/
def piles (a b : ι) (u : Pos m → ℕ) : ι → List ℕ :=
  Function.update (onePile a (List.ofFn fun i => u (.inl i))) b (List.ofFn fun j => u (.inr j))

variable {a b c : ι} (u : Pos m → ℕ)

lemma split_big (v : Fin (m + 2) → ℕ) : List.ofFn v =
    (List.ofFn fun i => v (Fin.castAdd 2 i)) ++ List.ofFn fun j => v (Fin.natAdd m j) :=
  List.ofFn_add

lemma phase_ge (hab : a ≠ b) (r : ℕ) {f : (ι → List ℕ) → ℝ} (h0 : ∀ S, 0 ≤ f S)
    (h1 : ∀ S, f S ≤ 1) :
    avg (fun σ => f (piles a b (u ∘ big σ))) - (rifflePassTV (m + 2) r : ℚ) ≤
      Script.expect (List.replicate r (.riffle a)) f (piles a b u) := by
  refine le_trans (le_of_eq ?_) (passes_ge a r h0 h1 (piles a b u) (fun i => u (.inl i))
    (by rw [piles, Function.update_of_ne hab, onePile_same]) (by omega))
  congr 2; funext σ; congr 1
  simp [piles, onePile, Function.update_comm hab, Function.comp_def]

lemma do_route (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    doStack a b (doCut a c m (piles a b u)) = piles a c (u ∘ route m) := by
  have ha : piles a b u a = List.ofFn fun i => u (.inl i) := by
    rw [piles, Function.update_of_ne hab, onePile_same]
  have hb : piles a b u b = List.ofFn fun j => u (.inr j) := by rw [piles, Function.update_self]
  have top : (piles a b u a).take m = List.ofFn fun i => u (.inl (Fin.castAdd 2 i)) := by
    rw [ha, split_big]; exact List.take_left' (by simp)
  have bottom : (piles a b u a).drop m = List.ofFn fun j => u (.inl (Fin.natAdd m j)) := by
    rw [ha, split_big]; exact List.drop_left' (by simp)
  funext i
  by_cases ia : i = a
  · subst ia
    rw [doStack, doCut, Function.update_of_ne hab, Function.update_self, Function.update_self,
      Function.update_of_ne hab.symm, Function.update_of_ne hbc, top, hb, piles,
      Function.update_of_ne hac, onePile_same, split_big fun i => (u ∘ route m) (.inl i)]
    simp only [Function.comp, route_top, route_bottom]
  by_cases ib : i = b
  · subst ib
    rw [doStack, Function.update_self, piles, Function.update_of_ne hbc, onePile_other ia]
  by_cases ic : i = c
  · subst ic
    rw [doStack, doCut, Function.update_of_ne ib, Function.update_of_ne ia,
      Function.update_of_ne ia, Function.update_self, bottom, piles, Function.update_self]
    simp only [Function.comp, route_rest]
  · rw [doStack, doCut, Function.update_of_ne ib, Function.update_of_ne ia,
      Function.update_of_ne ia, Function.update_of_ne ic, piles, Function.update_of_ne ib,
      onePile_other ia, piles, Function.update_of_ne ic, onePile_other ia]

lemma do_start (hab : a ≠ b) :
    doCut a b (m + 2) (newDeck (m + 4) a) = piles a b fun x : Pos m => (finSumFinEquiv x : ℕ) := by
  have r : List.range (m + 4) = (List.ofFn fun i : Fin (m + 2) => (i : ℕ)) ++
      List.ofFn fun j : Fin 2 => m + 2 + (j : ℕ) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, List.getElem_range]
    split <;> omega
  rw [doCut, newDeck, onePile_same, r, List.take_left' (by simp), List.drop_left' (by simp), piles,
    Function.update_comm hab.symm]
  simp [onePile]

/-- Read positions as `0, ..., m + 3`, the big pile first. -/
abbrev flat : Perm (Pos m) ≃ Perm (Fin (m + 4)) :=
  (finSumFinEquiv : Fin (m + 2) ⊕ Fin 2 ≃ Fin (m + 2 + 2)).permCongr

lemma do_finish (hab : a ≠ b) (π : Perm (Pos m)) :
    doStack a b (piles a b fun x => (finSumFinEquiv (π x) : ℕ)) =
      onePile a (deck (flat π)) := by
  have d : deck (flat π) =
      (List.ofFn fun i => (finSumFinEquiv (π (.inl i)) : ℕ)) ++
        List.ofFn fun j => (finSumFinEquiv (π (.inr j)) : ℕ) := by
    refine (List.ofFn_add (n := m + 2) (m := 2) (f := fun k => (flat π k : ℕ))).trans ?_
    congr 2 <;> funext i
    · exact congrArg (fun x => (finSumFinEquiv (π x) : ℕ)) (finSumFinEquiv_symm_apply_castAdd i)
    · exact congrArg (fun x => (finSumFinEquiv (π x) : ℕ)) (finSumFinEquiv_symm_apply_natAdd i)
  rw [doStack, d]
  funext i
  by_cases ib : i = b
  · subst ib; rw [Function.update_self, onePile_other hab.symm]
  by_cases ia : i = a
  · subst ia
    rw [Function.update_of_ne hab, Function.update_self, onePile_same, piles,
      Function.update_of_ne hab, onePile_same, Function.update_self]
  · rw [Function.update_of_ne ib, Function.update_of_ne ia, onePile_other ia, piles,
      Function.update_of_ne ib, onePile_other ia]

/-- The cards when the big pile and the resting cards read `π`. -/
abbrev order (π : Perm (Pos m)) : Pos m → ℕ := fun x => finSumFinEquiv (π x)

/-- Prefix a phase and a route to a script. -/
lemma phase_route_ge (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (r : ℕ) (rest : Script ι)
    {f : (ι → List ℕ) → ℝ} (h0 : ∀ S, 0 ≤ f S) (h1 : ∀ S, f S ≤ 1) {F : Perm (Pos m) → ℝ}
    {d : ℝ} (h : ∀ π, F π - d ≤ rest.expect f (piles a c (order π))) (π : Perm (Pos m)) :
    avg (fun σ => F (π * big σ * route m)) - ((rifflePassTV (m + 2) r : ℚ) + d) ≤
      Script.expect (List.replicate r (.riffle a) ++ .cut a c m :: .stack a b :: rest) f
        (piles a b (order π)) := by
  have mem := Script.expect_mem (.cut a c m :: .stack a b :: rest) h0 h1
  rw [Script.expect_append]
  refine le_trans ?_ (phase_ge _ hab r (fun S => (mem S).1) fun S => (mem S).2)
  rw [← sub_sub, sub_right_comm, ← avg_sub_const]
  refine sub_le_sub_right (avg_mono fun σ => (h _).trans (le_of_eq ?_)) _
  exact congrArg (rest.expect f) (do_route (order π ∘ big σ) hab hac hbc).symm

/-! ### The whole script -/

def restingScript (m r₀ r₁ r₂ : ℕ) : Script (Fin 3) :=
  .cut 0 1 (m + 2) :: (List.replicate r₀ (.riffle 0) ++ .cut 0 2 m :: .stack 0 1 ::
    (List.replicate r₁ (.riffle 0) ++ .cut 0 1 m :: .stack 0 2 ::
      (List.replicate r₂ (.riffle 0) ++ [.stack 0 1])))

theorem resting_ge (r₀ r₁ r₂ : ℕ) {f : (Fin 3 → List ℕ) → ℝ} (h0 : ∀ S, 0 ≤ f S)
    (h1 : ∀ S, f S ≤ 1) :
    avg (fun σ₀ => avg fun σ₁ => avg fun σ₂ => f (onePile 0 (deck (flat
        (big σ₀ * route m * big σ₁ * route m * big σ₂))))) -
      ((rifflePassTV (m + 2) r₀ + rifflePassTV (m + 2) r₁ + rifflePassTV (m + 2) r₂ : ℚ) : ℝ) ≤
      (restingScript m r₀ r₁ r₂).expect f (newDeck (m + 4) 0) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have last : ∀ π : Perm (Pos m), avg (fun σ₂ => f (onePile 0
      (deck (flat (π * big σ₂))))) - (rifflePassTV (m + 2) r₂ : ℚ) ≤
      Script.expect (List.replicate r₂ (.riffle 0) ++ [.stack 0 1]) f (piles 0 1 (order π)) := by
    intro π
    have mem := Script.expect_mem [.stack (0 : Fin 3) 1] h0 h1
    rw [Script.expect_append]
    refine le_trans (le_of_eq ?_) (phase_ge _ h01 r₂ (fun S => (mem S).1) fun S => (mem S).2)
    congr 2; funext σ
    exact congrArg f (do_finish h01 (π * big σ)).symm
  have all := phase_route_ge h01 h02 h12 r₀ _ h0 h1
    (phase_route_ge h02 h01 h12.symm r₁ _ h0 h1 last) 1
  change _ ≤ Script.expect _ f (doCut 0 1 (m + 2) (newDeck (m + 4) 0))
  rw [do_start h01]
  refine le_trans (le_of_eq ?_) all
  simp only [one_mul]
  push_cast; ring

/-- With uniform phases, every deck keeps at least this share of its probability. -/
def share (m : ℕ) : ℚ := (m + 4) * (m + 3) * (m * (m - 1)) / ((m + 2) * (m + 1)) ^ 2

lemma ideal_ge (hm : 0 < m) {G : Perm (Fin (m + 4)) → ℝ} (hG : ∀ σ, 0 ≤ G σ) :
    share m * ((∑ σ, G σ) / (m + 4).factorial) ≤
      avg fun σ₀ => avg fun σ₁ => avg fun σ₂ => G (flat
        (big σ₀ * route m * big σ₁ * route m * big σ₂ : Perm (Pos m))) := by
  classical
  have count : ∑ σ₀ : Perm (Fin (m + 2)), ∑ σ₁ : Perm (Fin (m + 2)), ∑ σ₂ : Perm (Fin (m + 2)),
      G (flat
        (big σ₀ * route m * big σ₁ * route m * big σ₂ : Perm (Pos m))) =
      ∑ g : Perm (Pos m), ((∑ σ₀ : Perm (Fin (m + 2)), ∑ σ₁ : Perm (Fin (m + 2)),
        ∑ σ₂ : Perm (Fin (m + 2)), if big σ₀ * route m * big σ₁ * route m * big σ₂ = g
          then 1 else 0 : ℕ) : ℝ) * G (flat g) := by
    push_cast
    simp only [Finset.sum_mul]
    refine Eq.symm (sum_comm.trans (sum_congr rfl fun σ₀ _ => ?_))
    refine sum_comm.trans (sum_congr rfl fun σ₁ _ => ?_)
    refine sum_comm.trans (sum_congr rfl fun σ₂ _ => ?_)
    simp
  have low : (m * (m - 1) * m.factorial * m.factorial : ℕ) * ∑ σ, G σ ≤
      ∑ σ₀ : Perm (Fin (m + 2)), ∑ σ₁ : Perm (Fin (m + 2)), ∑ σ₂ : Perm (Fin (m + 2)),
        G (flat
        (big σ₀ * route m * big σ₁ * route m * big σ₂ : Perm (Pos m))) := by
    rw [count, ← Equiv.sum_comp (flat (m := m)) G, mul_sum]
    exact sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (by exact_mod_cast routed_ge g) (hG _)
  simp only [avg, ← sum_div, div_div]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) low
  have f2 : ((m + 2).factorial : ℝ) = (m + 2) * (m + 1) * m.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have f4 : ((m + 4).factorial : ℝ) = (m + 4) * (m + 3) * (m + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [f4, f2, share]
  push_cast [Nat.cast_pred hm]
  field_simp

/-- **Distance from uniform.** -/
theorem resting_tv_le {cap r₀ r₁ r₂ : ℕ} (hm : 0 < m)
    (h : (restingScript m r₀ r₁ r₂).Plays cap (m + 4) 0 0) :
    (restingScript m r₀ r₁ r₂).tv (m + 4) 0 0 ≤ ((1 - share m + (rifflePassTV (m + 2) r₀ +
      rifflePassTV (m + 2) r₁ + rifflePassTV (m + 2) r₂) : ℚ) : ℝ) := by
  refine h.tv_le fun E _ => ?_
  have hE : ∀ S : Fin 3 → List ℕ, (0 : ℝ) ≤ (if E (S 0) then 1 else 0) ∧
      (if E (S 0) then 1 else 0) ≤ (1 : ℝ) := fun S => by split <;> norm_num
  have real := resting_ge (m := m) r₀ r₁ r₂ (fun S => (hE S).1) fun S => (hE S).2
  have ideal := ideal_ge hm (G := fun σ => if E (deck σ) then 1 else 0)
    fun σ => by split <;> norm_num
  simp only [onePile_same] at real
  rw [sum_boole] at ideal
  set q : ℝ := (#{σ : Perm (Fin (m + 4)) | E (deck σ)} : ℝ) / (m + 4).factorial
  have hq : q ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (card_le_univ _).trans (by simp [Fintype.card_perm])
  have hs : (share m : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [share]; push_cast
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (m : ℝ)]
  push_cast at real ⊢
  nlinarith

/-! ### 52 cards -/

instance (cap : ℕ) : ∀ (a : Action ι) (D : ι → List (Option ℕ)), Decidable (a.Legal cap D)
  | .riffle _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | .cut _ _ _, _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
  | .stack _ _, _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance decidableLegal (cap : ℕ) :
    ∀ (as : Script ι) (D : ι → List (Option ℕ)), Decidable (as.Legal cap D)
  | [], _ => inferInstanceAs (Decidable True)
  | a :: as, D => @instDecidableAnd _ _ _ (decidableLegal cap as (a.view D))

lemma fifty_two_plays : (restingScript 48 14 14 15).Plays 50 52 0 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

lemma fifty_two_time : (restingScript 48 14 14 15).time reference 52 0 = 141 := by
  decide +kernel

lemma fifty_passes : rifflePassTV 50 14 ≤ 254 / 100000 ∧ rifflePassTV 50 15 ≤ 127 / 100000 := by
  simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

lemma fifty_two_tv : (restingScript 48 14 14 15).tv 52 0 0 ≤ (1 / 100 : ℚ) := by
  refine (resting_tv_le (by norm_num) fifty_two_plays).trans ?_
  have : 1 - share 48 + (rifflePassTV 50 14 + rifflePassTV 50 14 + rifflePassTV 50 15) ≤
      1 / 100 := by
    have := fifty_passes
    have : share 48 = 52 * 51 * (48 * 47) / (50 * 49) ^ 2 := by norm_num [share]
    rw [this]; norm_num; linarith
  exact_mod_cast this

/-- **52 cards, both directions.**  The fastest shuffle to within 1/100 of uniform
takes between 22 and 141 seconds under the reference prices. -/
theorem fifty_two :
    (∃ as : Script (Fin 3), as.Plays 50 52 0 0 ∧ as.tv 52 0 0 ≤ (1 / 100 : ℚ) ∧
      as.time reference 52 0 = 141) ∧
    ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (as : Script ι) (r r' : ι),
      as.Plays 50 52 r r' → as.tv 52 r r' ≤ (1 / 100 : ℚ) → 22 ≤ as.time reference 52 r :=
  ⟨⟨_, fifty_two_plays, fifty_two_tv, fifty_two_time⟩, fun _ _ _ _ _ _ h hε => time_ge_52 h hε⟩

end Shufflemath.HumanTime
