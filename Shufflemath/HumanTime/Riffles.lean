module

public import Shufflemath.HumanTime.LowerBound
public import Shufflemath.HumanTime.Slices

@[expose] public section

/-!
# Riffling one pile, for every number of cards

`riffles_tv`: `m` riffles bring `n` cards within `n (n - 1) / 2 ^ (m + 1)` of uniform, since no order
is rarer than under uniform by more than that share (`mass_passes_ge`).
-/

set_option linter.unusedSectionVars false

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck

/-- The birthday bound: `n` labels out of `a` are mostly different. -/
lemma descFactorial_ge {a : ℕ} (ha : 0 < a) (n : ℕ) :
    (a : ℝ) ^ n * (1 - n * (n - 1) / (2 * a)) ≤ a.descFactorial n := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  induction n with
  | zero => simp
  | succ n ih =>
    have sub : (a : ℝ) - n ≤ (a - n : ℕ) := by
      rw [sub_le_iff_le_add]; exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl
    have up : (a.descFactorial n : ℝ) ≤ a ^ n := by exact_mod_cast Nat.descFactorial_le_pow a n
    rw [Nat.descFactorial_succ]
    push_cast
    have e : (a : ℝ) ^ (n + 1) * (1 - (n + 1) * (n + 1 - 1) / (2 * a)) =
        a * (a ^ n * (1 - n * (n - 1) / (2 * a))) - n * a ^ n := by field_simp; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left ih ha'.le
    have h2 := mul_le_mul_of_nonneg_left up (Nat.cast_nonneg (α := ℝ) n)
    have h3 := mul_le_mul_of_nonneg_right sub (Nat.cast_nonneg (α := ℝ) (a.descFactorial n))
    linarith

/-- No order is much rarer than under uniform. -/
lemma mass_passes_ge {n : ℕ} (hn : 0 < n) (r : ℕ) (q : Equiv.Perm (Fin n)) :
    (1 - n * (n - 1) / 2 ^ (r + 1)) / n.factorial ≤ (Dist.mass (powConv (singleRiffleLaw n) r) q : ℝ) := by
  rw [powConv_singleRiffleLaw_eq_gsrPermutationLaw n hn r, gsrPermutationLaw_mass]
  have hd := descentCount_lt n hn q.symm
  have mono : (2 ^ r).choose n ≤ (2 ^ r + n - 1 - descentCount n q.symm).choose n := Nat.choose_le_choose n (by omega)
  have low := descFactorial_ge (a := 2 ^ r) (by positivity) n
  rw [Nat.descFactorial_eq_factorial_mul_choose] at low
  have mono : ((2 ^ r).choose n : ℝ) ≤ ((2 ^ r + n - 1 - descentCount n q.symm).choose n : ℕ) := by exact_mod_cast mono
  have hf : (0 : ℝ) < n.factorial := by positivity
  push_cast at low ⊢
  rw [div_le_div_iff₀ hf (by positivity)]
  have := mul_le_mul_of_nonneg_left mono hf.le
  rw [pow_succ, mul_comm (2 ^ r : ℝ) 2]
  linarith

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {n cap : ℕ}

lemma onePile_ext {α : Type*} {S : ι → List α} {r : ι} {l : List α} (h : S r = l)
    (h' : ∀ i ≠ r, S i = []) : S = onePile r l := by
  funext i
  by_cases c : i = r
  · subst c; rw [h, onePile_same]
  · rw [h' i c, onePile_other c]

lemma riffles_legal (r : ι) (h2 : 2 ≤ n) (hcap : n ≤ cap) (m : ℕ) {l : List (Option ℕ)} (hl : l.length = n) :
    Script.Legal cap (List.replicate m (.riffle r)) (onePile r l) ∧
      ∀ i ≠ r, Script.view (List.replicate m (.riffle r)) (onePile r l) i = [] := by
  induction m generalizing l with
  | zero => exact ⟨trivial, fun i hi => onePile_other hi _⟩
  | succ m ih =>
    have e : (Action.riffle r).view (onePile r l) = onePile r (List.replicate n none) :=
      onePile_ext (by simp [Action.view, onePile_same, hl]) fun i hi => by
        simp [Action.view, hi, onePile_other hi]
    have := ih (l := List.replicate n none) (by simp)
    simp only [List.replicate_succ, Script.Legal, Script.view, e]
    exact ⟨⟨⟨by simpa [onePile_same, hl], by simpa [onePile_same, hl]⟩, this.1⟩, this.2⟩

/-- **The birthday bound for riffling.** -/
lemma riffles_tv (r : ι) (h2 : 2 ≤ n) (m : ℕ) :
    Script.tv n (List.replicate m (.riffle r)) r r ≤ n * (n - 1) / 2 ^ (m + 1) := by
  have legal := riffles_legal (cap := n) r h2 le_rfl m (l := (List.range n).map some) (by simp)
  have plays : Script.Plays n n (List.replicate m (.riffle r)) r r := ⟨legal.1, legal.2⟩
  refine plays.tv_le fun E _ => ?_
  have start : newDeck n r r = List.ofFn (Fin.val : Fin n → ℕ) := by
    rw [newDeck, onePile_same]; exact List.ext_getElem (by simp) (by simp)
  rw [expect_passes r m _ _ _ start, ex]
  simp only [update_self]
  have hf : (0 : ℝ) < n.factorial := by positivity
  set η : ℝ := n * (n - 1) / 2 ^ (m + 1)
  have hη : 0 ≤ η := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast h2
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have count : (#{σ : Equiv.Perm (Fin n) | E (deck σ)} : ℝ) ≤ n.factorial := by
    have := card_filter_le (univ : Finset (Equiv.Perm (Fin n))) fun σ => E (deck σ)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
    exact_mod_cast this
  calc _ ≤ #{σ : Equiv.Perm (Fin n) | E (deck σ)} * ((1 - η) / n.factorial) := by
        rw [mul_div_assoc', div_sub' hf.ne', div_le_div_iff_of_pos_right hf]
        nlinarith
    _ = ∑ σ : Equiv.Perm (Fin n), (1 - η) / n.factorial * (if E (deck σ) then (1 : ℝ) else 0) := by
        rw [← mul_sum, sum_boole, mul_comm]
    _ ≤ _ := by
        refine sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (mass_passes_ge (by omega) m σ) ?_
        split <;> norm_num

end Shufflemath.HumanTime
