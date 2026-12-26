module

public import Shufflemath.HumanTime.LowerBound

@[expose] public section

/-!
# What is drawn from a shuffled pile

If a script leaves the pile within `ε` of uniform, then whatever is seen of the pile afterwards is within `ε` of fair: the first hundred cards,
the hands of all players, or the draws of game after game, as long as used cards are set aside and not put back.  So a big pile needs one good shuffle
for all the games until it runs out, not one for each game.

Filler cards do no harm either: shuffle them with the rest and skip them when they are drawn (`Script.Plays.fair_filled`, `share_filled`).  So a plan for 500 cards serves any
smaller pile that is filled up to 500.
-/

namespace Shufflemath.HumanTime

open Equiv

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {cap n : ℕ} {as : Script ι} {r r' : ι}

/-- The share of all orders of `n` cards with the property `E`. -/
noncomputable def share (n : ℕ) (E : List ℕ → Prop) [DecidablePred E] : ℝ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => E (deck σ)).card / n.factorial

/-- The chance that the shuffled pile has the property `E`. -/
noncomputable def Script.chance (n : ℕ) (as : Script ι) (r r' : ι) (E : List ℕ → Prop) [DecidablePred E] : ℝ :=
  as.expect (fun S => if E (S r') then 1 else 0) (newDeck n r)

/-- **Every event is as likely as in a uniform pile, up to the distance.** -/
theorem Script.Plays.fair (h : as.Plays cap n r r') (E : List ℕ → Prop) [DecidablePred E] :
    |as.chance n r r' E - share n E| ≤ as.tv n r r' := by
  have up := h.event_le E
  have down := h.event_le fun l => ¬E l
  have one : as.chance n r r' E + as.chance n r r' (fun l => ¬E l) = 1 := by
    have e := h.expect_eq_sum fun _ => 1
    have s := h.sum_prob_sub
    unfold Script.chance
    rw [h.expect_eq_sum fun l => if E l then 1 else 0, h.expect_eq_sum fun l => if ¬E l then 1 else 0, ← Finset.sum_add_distrib]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at s
    have all : ∑ _σ : Equiv.Perm (Fin n), (1 / n.factorial : ℝ) = 1 := by
      simp [Fintype.card_perm, Nat.factorial_ne_zero]
    rw [all] at s
    refine Eq.trans ?_ s
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp
  have parts : share n E + share n (fun l => ¬E l) = 1 := by
    unfold share
    rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact div_self (by exact_mod_cast n.factorial_ne_zero)
  change as.chance n r r' E ≤ share n E + _ at up
  change as.chance n r r' (fun l => ¬E l) ≤ share n (fun l => ¬E l) + _ at down
  rw [abs_le]
  constructor <;> linarith

/-- The cards that game after game takes from the top, `k` in each, used cards being set aside. -/
def draws (k : ℕ) (l : List ℕ) (game : ℕ) : List ℕ := (l.drop (k * game)).take k

/-- **One shuffle for many games**: whatever is asked about the draws of all games together is as likely as with a uniform pile, up to `ε`. -/
theorem Script.Plays.fair_games (h : as.Plays cap n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε) (k : ℕ) (E : (ℕ → List ℕ) → Prop) [DecidablePred E] :
    |as.chance n r r' (fun l => E (draws k l)) - share n fun l => E (draws k l)| ≤ ε := (h.fair _).trans hε

/-! ### Filler cards -/

section filler

variable {m : ℕ} (hm : m ≤ n)

/-- Rename the real cards, not the fillers. -/
def rename (ρ : Perm (Fin m)) (x : ℕ) : ℕ := if h : x < m then ρ ⟨x, h⟩ else x

lemma rename_lt (ρ : Perm (Fin m)) (x : ℕ) : rename ρ x < m ↔ x < m := by
  unfold rename; split_ifs with h
  · simp [h]
  · exact Iff.rfl

/-- The real cards among all. -/
def real : Fin m ≃ {x : Fin n // (x : ℕ) < m} where
  toFun i := ⟨Fin.castLE hm i, i.isLt⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma extend_val (ρ : Perm (Fin m)) (x : Fin n) : ((ρ.extendDomain (real hm) x : Fin n) : ℕ) = rename ρ x := by
  by_cases h : (x : ℕ) < m
  · rw [Perm.extendDomain_apply_subtype (p := fun x : Fin n => (x : ℕ) < m) ρ (real hm) h, rename, dite_eq_left h]; rfl
  · rw [Perm.extendDomain_apply_not_subtype (p := fun x : Fin n => (x : ℕ) < m) ρ (real hm) h, rename, dite_eq_right h]

lemma filter_extend (ρ : Perm (Fin m)) (σ : Perm (Fin n)) :
    (deck (ρ.extendDomain (real hm) * σ)).filter (· < m) = ((deck σ).filter (· < m)).map (rename ρ) := by
  have e : deck (ρ.extendDomain (real hm) * σ) = (deck σ).map (rename ρ) := by
    simp only [deck, List.map_ofFn]
    congr 1; funext k
    exact extend_val hm ρ (σ k)
  rw [e, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by simp [rename_lt]

lemma deck_rename (ρ : Perm (Fin m)) : (deck (1 : Perm (Fin m))).map (rename ρ) = deck ρ := by
  simp only [deck, List.map_ofFn]
  congr 1; funext k
  simp [rename]

include hm in
lemma exists_real (σ : Perm (Fin n)) : ∃ ρ : Perm (Fin m), (deck σ).filter (· < m) = deck ρ := by
  refine exists_deck ((List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun x => ?_)
  · exact (List.nodup_ofFn.mpr fun a b h => σ.injective (Fin.ext h)).filter _
  · simp only [List.mem_filter, deck, List.mem_ofFn, decide_eq_true_eq, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨⟨σ.symm ⟨x, by omega⟩, by simp⟩, h⟩⟩

open Classical in
include hm in
lemma real_even (ρ : Perm (Fin m)) : (Finset.univ.filter fun σ : Perm (Fin n) => (deck σ).filter (· < m) = deck ρ).card =
    (Finset.univ.filter fun σ : Perm (Fin n) => (deck σ).filter (· < m) = deck (1 : Perm (Fin m))).card := by
  symm
  refine Finset.card_equiv (Equiv.mulLeft (ρ.extendDomain (real hm))) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulLeft, filter_extend]
  constructor
  · intro h; rw [h, deck_rename]
  · intro h
    obtain ⟨τ, e⟩ := exists_real hm σ
    rw [e, ← deck_rename τ, List.map_map, ← deck_rename ρ] at h
    have : ρ * τ = ρ := by
      refine deck_injective ?_
      rw [← deck_rename (ρ * τ), ← deck_rename ρ, ← h]
      refine List.map_congr_left fun x hx => ?_
      have hx : x < m := by simp only [deck, List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; exact Fin.isLt _
      simp [rename, hx]
    rw [e, mul_eq_left.mp this]

include hm in
/-- Skipping the fillers of a uniform pile leaves the real cards uniform. -/
theorem share_filled (E : List ℕ → Prop) [DecidablePred E] : (share n fun l => E (l.filter (· < m))) = share m E := by
  classical
  set c := (Finset.univ.filter fun σ : Perm (Fin n) => (deck σ).filter (· < m) = deck (1 : Perm (Fin m))).card with hc
  have count : ∀ (E : List ℕ → Prop) [DecidablePred E], (Finset.univ.filter fun σ : Perm (Fin n) => E ((deck σ).filter (· < m))).card =
      (Finset.univ.filter fun ρ : Perm (Fin m) => E (deck ρ)).card * c := fun E _ => by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun σ => (exists_real hm σ).choose) (t := Finset.univ.filter fun ρ : Perm (Fin m) => E (deck ρ))
      fun σ hσ => by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
        rwa [← (exists_real hm σ).choose_spec]]
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [hc, ← real_even hm ρ]
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
    have s := (exists_real hm σ).choose_spec
    exact ⟨fun h => by rw [s, h.2], fun h => ⟨by rw [h]; exact hρ, deck_injective (by rw [← s, h])⟩⟩
  have all := count fun _ => True
  simp only [Finset.filter_true, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at all
  rw [share, share, count E, all]
  have c0 : (c : ℝ) ≠ 0 := fun z => by
    have : c = 0 := by exact_mod_cast z
    rw [this, mul_zero] at all
    exact n.factorial_ne_zero all
  push_cast
  exact mul_div_mul_right _ _ c0

include hm in
/-- **Filler**: shuffle `m` real cards, numbered below `m`, together with `n - m` fillers and skip the fillers when they are drawn.  Then the real cards are
as close to uniform as the plan for `n` cards says. -/
theorem Script.Plays.fair_filled (h : as.Plays cap n r r') {ε : ℚ} (hε : as.tv n r r' ≤ ε) (E : List ℕ → Prop) [DecidablePred E] :
    |as.chance n r r' (fun l => E (l.filter (· < m))) - share m E| ≤ ε := by
  rw [← share_filled hm E]; exact (h.fair _).trans hε

end filler

end Shufflemath.HumanTime
