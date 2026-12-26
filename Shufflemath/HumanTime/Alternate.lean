module

public import Shufflemath.HumanTime.Levels
public import Shufflemath.HumanTime.Rounds

@[expose] public section

/-!
# Two routes that take turns

`pair u κ κ'` is phase, route `κ`, phase, route `κ'`, phase, less the average.  It is not symmetric, but it treats all cards alike, so
`Levels.lean` applies, and `mixesBy_of_pair` turns the squares of its powers into a mixing rate of the ideal chain.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {N : ℕ} {C : Type*} [DecidableEq C] {u : Fin N → C}

lemma mean_alike : TreatsAlike (mean u) := fun f π => by funext σ; simp only [mean_apply, mul_assoc]

lemma twoPhases_alike (κ : Perm (Fin N)) : TreatsAlike (twoPhases u κ) := fun f π => by
  funext σ
  have r : ∀ f : Perm (Fin N) → ℝ, mean u (fun σ => f (σ * π)) = fun σ => mean u f (σ * π) := fun f => mean_alike f π
  rw [twoPhases_apply, twoPhases_apply, r]
  exact congrFun (r fun σ => mean u f (κ * σ)) σ

lemma twoPhases_symm {κ : Perm (Fin N)} (hκ : κ * κ = 1) (f g : Perm (Fin N) → ℝ) :
    ∑ σ, twoPhases u κ f σ * g σ = ∑ σ, f σ * twoPhases u κ g σ := by
  simp only [twoPhases_apply]
  rw [mean_symm, carry_symm hκ, mean_symm]

lemma twoPhases_one (κ : Perm (Fin N)) (c : ℝ) : twoPhases u κ (fun _ => c) = fun _ => c := by
  funext σ; rw [twoPhases_apply, mean_const]; exact congrFun (mean_const c) σ

lemma avg_twoPhases (κ : Perm (Fin N)) (f : Perm (Fin N) → ℝ) : avg (twoPhases u κ f) = avg f := by
  rw [twoPhases_apply, avg_mean, avg_carry, avg_mean]

variable (u) in
/-- Two routes, less the average. -/
noncomputable def pair (κ κ' : Perm (Fin N)) : Module.End ℝ (Perm (Fin N) → ℝ) := twoPhases u κ * twoPhases u κ' - flat

variable {κ κ' : Perm (Fin N)}

lemma pair_apply (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    pair u κ κ' f σ = twoPhases u κ (twoPhases u κ' f) σ - avg f := rfl

lemma pair_alike : TreatsAlike (pair u κ κ') := fun f π => by
  funext σ
  rw [pair_apply, pair_apply, twoPhases_alike, twoPhases_alike]
  exact congrArg _ (congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight π) f))

lemma pair_adj (hκ : κ * κ = 1) (hκ' : κ' * κ' = 1) (f g : Perm (Fin N) → ℝ) :
    ∑ σ, pair u κ κ' f σ * g σ = ∑ σ, f σ * pair u κ' κ g σ := by
  simp only [pair_apply, sub_mul, mul_sub, sum_sub_distrib]
  rw [twoPhases_symm hκ, twoPhases_symm hκ']
  simp only [avg, ← sum_mul, ← mul_sum]
  ring

lemma pair_const : pair u κ κ' (fun _ => 1) = 0 := by
  funext σ
  rw [pair_apply, twoPhases_one, twoPhases_one, avg_const, sub_self]; rfl

lemma pair_pow (k : ℕ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) :
    (pair u κ κ' ^ (k + 1)) f σ = ((twoPhases u κ * twoPhases u κ') ^ (k + 1)) f σ - avg f := by
  induction k generalizing σ with
  | zero => rw [zero_add, pow_one, pow_one]; rfl
  | succ k ih =>
    have e : (pair u κ κ' ^ (k + 1)) f = ((twoPhases u κ * twoPhases u κ') ^ (k + 1)) f - fun _ => avg f := funext ih
    have ak : ∀ k, avg (((twoPhases u κ * twoPhases u κ') ^ k) f) = avg f := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, avg_twoPhases, avg_twoPhases, ih]
    rw [pow_succ', mul_apply_eq_comp, e, map_sub, Pi.sub_apply, pair_apply, pair_apply, ak, twoPhases_one,
      twoPhases_one, avg_const, sub_self, sub_zero, pow_succ' (twoPhases u κ * twoPhases u κ') (k + 1)]
    rfl

/-! ### The ideal chain -/

variable {p : ℕ} {n : Fin p → ℕ} (hs : ∑ i, n i = N) {u : Fin N → Fin p} (hu : ∀ v j, u (posn hs v j) = v)

/-- The routes `κ (m + k), …, κ (m + 1)`, with phases around them. -/
noncomputable def word (u : Fin N → Fin p) (κ : ℕ → Perm (Fin N)) (m : ℕ) : ℕ → Module.End ℝ (Perm (Fin N) → ℝ)
  | 0 => 1
  | k + 1 => twoPhases u (κ (m + k + 1)) * word u κ m k

lemma word_even {κ : ℕ → Perm (Fin N)} (turn : ∀ m, κ (m + 2) = κ m) (m R : ℕ) :
    word u κ m (2 * R) = (twoPhases u (κ (m + 2)) * twoPhases u (κ (m + 1))) ^ R := by
  have far : ∀ R m, κ (m + 2 * R) = κ m := fun R => by
    induction R with
    | zero => exact fun _ => rfl
    | succ R ih => exact fun m => by rw [show m + 2 * (R + 1) = m + 2 * R + 2 by ring, turn, ih]
  induction R with
  | zero => rfl
  | succ R ih =>
    rw [show 2 * (R + 1) = 2 * R + 1 + 1 by ring, word, word, ih, pow_succ', ← mul_assoc,
      show m + (2 * R + 1) + 1 = m + 2 + 2 * R by ring, far, show m + 2 * R + 1 = m + 1 + 2 * R by ring, far]

include hu in
/-- Powers of a pair of routes bound the ideal chain. -/
theorem mixesBy_of_pair {K : ℕ → Deck N} (hK : ∀ m, K m * K m = 1) (turn : ∀ m, K (m + 2) = K m) {q : ℕ → ℚ}
    (h : ∀ k, 1 ≤ q k ∨ 2 ≤ k ∧ Real.sqrt (squares (pair u (K 0) (K 1) ^ (k / 2))) / 2 ≤ q k) : MixesBy hs K q := by
  have Ki : ∀ m, (K m)⁻¹ = K m := fun m => inv_eq_of_mul_eq_one_left (hK m)
  intro m k G w hG σ
  have w0 := hG.nonneg
  have inside : ∀ k, ∀ {G : Deck N → ℝ} {lo : ℝ}, (∀ σ, lo ≤ G σ ∧ G σ ≤ lo + w) → ∀ m σ,
      lo ≤ chain (ideal hs) (fun m => shift (K m)) m k G σ ∧ chain (ideal hs) (fun m => shift (K m)) m k G σ ≤ lo + w := by
    intro k G lo hl m
    induction k with
    | zero => exact hl
    | succ k ih => exact fun σ => ⟨(ex_const _ lo).ge.trans (ex_mono _ fun y => (ih _).1),
        (ex_mono _ fun y => (ih _).2).trans (ex_const _ _).le⟩
  rcases h k with q1 | ⟨k2, h⟩
  · obtain ⟨lo, hl⟩ := hG
    have a := avg_mem hl
    have v := inside (k + 1) hl m σ
    refine (abs_le.mpr ⟨by linarith, by linarith⟩ : _ ≤ w).trans ?_
    exact le_mul_of_one_le_right w0 (by exact_mod_cast q1)
  set g : Deck N → ℝ := fun d => ex (ideal hs d) fun y => G (shift (K m) y)
  have gw : Within w g := (hG.comp (shift (K m))).ex (ideal hs)
  have gavg : avg g = avg G := by
    rw [avg_ideal_piles hs fun y => G (shift (K m) y)]; exact avg_shift (K m) G
  have a : avg (fun σ : Deck N => g σ⁻¹) = avg G := by
    rw [← gavg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.inv (Deck N)) g)
  -- on inverses
  have inner : ∀ k, (fun σ => chain (ideal hs) (fun m => shift (K m)) m (k + 1) G σ⁻¹) = word u K m k fun σ => g σ⁻¹ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have col : Coloured u (word u K m k fun σ => g σ⁻¹) := by
        cases k with
        | zero =>
          have : (fun σ => g σ⁻¹) = mean u fun σ => G (shift (K m) σ⁻¹) := by
            funext σ
            rw [show g σ⁻¹ = _ from ideal_eq hs hu _ σ⁻¹, inv_inv]
          change Coloured u fun σ => g σ⁻¹
          rw [this]; exact mean_coloured _
        | succ k => exact mean_coloured _
      rw [word, mul_apply_eq_comp]
      funext σ
      rw [twoPhases_apply, mean_of_coloured col, ← ih, chain, idealStep, ideal_eq hs hu, inv_inv]
      refine congrFun (congrArg (mean u) (funext fun τ => ?_)) σ
      change _ = chain (ideal hs) (fun m => shift (K m)) m (k + 1) G (K (m + k + 1) * τ)⁻¹
      rw [mul_inv_rev, Ki]; rfl
  -- an even number of routes
  have even : ∀ R, 0 < R → ∀ σ, |chain (ideal hs) (fun m => shift (K m)) m (2 * R + 1) G σ - avg G| ≤
      w * (Real.sqrt (squares (pair u (K 0) (K 1) ^ R)) / 2) := by
    intro R R0 σ
    have at_σ := congrFun (inner (2 * R)) σ⁻¹
    simp only [inv_inv] at at_σ
    rw [at_σ, word_even turn]
    obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero R0.ne'
    have two : ∀ i j, squares (pair u (K i) (K j) ^ (R + 1)) = squares (pair u (K j) (K i) ^ (R + 1)) := fun i j =>
      squares_adj (adj_pow (pair_adj (hK j) (hK i)) _)
    have parity : ∀ m, (K m = K 0 ∧ K (m + 1) = K 1) ∨ (K m = K 1 ∧ K (m + 1) = K 0) := fun m => by
      induction m with
      | zero => exact .inl ⟨rfl, rfl⟩
      | succ m ih => rw [show m + 1 + 1 = m + 2 from rfl, turn]; exact ih.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩
    have same : squares (pair u (K (m + 2)) (K (m + 1)) ^ (R + 1)) = squares (pair u (K 0) (K 1) ^ (R + 1)) := by
      rw [turn]
      rcases parity m with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      exact two 1 0
    have far := abs_le_squares ((pair_alike (u := u)).pow (R + 1)) (adj_pow (pair_adj (hK (m + 2)) (hK (m + 1))) (R + 1))
      (by rw [pow_succ, mul_apply_eq_comp, pair_const, map_zero]) (gw.comp (·⁻¹)) σ⁻¹
    rw [pair_pow, a, same] at far
    exact far
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h w0)
  have R0 : 0 < k / 2 := by omega
  rcases Nat.even_or_odd' k with ⟨R, e | e⟩
  · have : k / 2 = R := by omega
    rw [this] at R0 ⊢; rw [e]; exact even R R0 σ
  · have : k / 2 = R := by omega
    rw [this] at R0 ⊢; rw [e, chain, idealStep]
    exact ex_const (ideal hs σ) (avg G) ▸ abs_ex_sub_le _ fun y => even R R0 (shift _ y)

end Shufflemath.HumanTime
