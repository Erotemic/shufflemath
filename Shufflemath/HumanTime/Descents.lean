module

public import Shufflemath.HumanTime.Riffles

@[expose] public section

/-!
# `(3 / 2) log₂ n` riffles for one pile

Bayer and Diaconis: after `r` riffles the share of an order depends on its number of descents only, and to first order it is off by
`n / 2 ^ r` times what the descents are off their mean.  Descents of places that are not neighbours are uncorrelated, since exchanging two
neighbouring places turns one of them over (`descents_square`).  So the distance is about `n ^ (3 / 2) / 2 ^ r`
(`rifflePassTV_le_cube`), where the birthday bound (`riffles_tv`) has `n ^ 2 / 2 ^ (r + 1)`.
-/

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck Equiv

/-! ### Descents -/

lemma descentCount_eq (n : ℕ) (p : Perm (Fin n)) : descentCount n p = ∑ i ∈ range (n - 1), descentMask n p i := by rfl

/-- A descent, off its mean. -/
noncomputable def offMean (n : ℕ) (i : ℕ) (p : Perm (Fin n)) : ℝ := 1 / 2 - descentMask n p i

lemma offMean_abs (n i : ℕ) (p : Perm (Fin n)) : |offMean n i p| ≤ 1 / 2 := by
  have := descentMask_le_one n p i
  have : (descentMask n p i : ℝ) ≤ 1 := by exact_mod_cast this
  have : (0 : ℝ) ≤ descentMask n p i := Nat.cast_nonneg _
  rw [offMean, abs_le]; constructor <;> linarith

lemma offMean_swap {n i : ℕ} (hi : i + 1 < n) (p : Perm (Fin n)) :
    offMean n i (p * swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = -offMean n i p := by
  have ne : (p ⟨i, by omega⟩).val ≠ (p ⟨i + 1, hi⟩).val := fun e => by
    have := p.injective (Fin.ext e); simp at this
  simp only [offMean, descentMask, hi, dite_true, Perm.mul_apply, swap_apply_left, swap_apply_right]
  split_ifs <;> first | omega | norm_num

lemma offMean_far {n i j : ℕ} (hi : i + 1 < n) (far : j + 1 < i ∨ i + 1 < j) (p : Perm (Fin n)) :
    offMean n j (p * swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) = offMean n j p := by
  unfold offMean descentMask
  by_cases hj : j + 1 < n
  · have a : swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ ⟨j, by omega⟩ = ⟨j, by omega⟩ :=
      swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)
    have b : swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = ⟨j + 1, hj⟩ :=
      swap_apply_of_ne_of_ne (by simp; omega) (by simp; omega)
    simp only [hj, dite_true, Perm.mul_apply, a, b]
  · simp only [hj, dite_false]

/-- Descents are off their mean by about `√n`. -/
lemma descents_square (n : ℕ) :
    ∑ p : Perm (Fin n), (∑ i ∈ range (n - 1), offMean n i p) ^ 2 ≤ n.factorial * (3 / 4 * n) := by
  have pair : ∀ i ∈ range (n - 1), ∀ j ∈ range (n - 1), ∑ p : Perm (Fin n), offMean n i p * offMean n j p ≤
      if j ∈ Icc (i - 1) (i + 1) then n.factorial * (1 / 4 : ℝ) else 0 := by
    intro i hi j _
    have hi : i + 1 < n := by have := mem_range.mp hi; omega
    split_ifs with near
    · refine (sum_le_card_nsmul _ _ (1 / 4 : ℝ) fun p _ => ?_).trans (by simp [Fintype.card_perm])
      have := mul_le_mul (offMean_abs n i p) (offMean_abs n j p) (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      exact (le_abs_self _).trans (this.trans (by norm_num))
    · have far : j + 1 < i ∨ i + 1 < j := by rw [mem_Icc] at near; omega
      have := Equiv.sum_comp (Equiv.mulRight (swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩)) fun p => offMean n i p * offMean n j p
      simp only [Equiv.coe_mulRight, offMean_swap hi, offMean_far hi far, neg_mul, sum_neg_distrib] at this
      linarith
  calc _ = ∑ i ∈ range (n - 1), ∑ j ∈ range (n - 1), ∑ p : Perm (Fin n), offMean n i p * offMean n j p := by
        simp only [sq, sum_mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ i ∈ range (n - 1), n.factorial * (3 / 4 : ℝ) := by
        refine sum_le_sum fun i hi => (sum_le_sum fun j hj => pair i hi j hj).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have : #((range (n - 1)).filter fun j => j ∈ Icc (i - 1) (i + 1)) ≤ 3 :=
          (card_le_card fun j hj => (mem_filter.mp hj).2).trans (by rw [Nat.card_Icc]; omega)
        have : (#((range (n - 1)).filter fun j => j ∈ Icc (i - 1) (i + 1)) : ℝ) ≤ 3 := by exact_mod_cast this
        have f0 : (0 : ℝ) < n.factorial := by positivity
        nlinarith
    _ ≤ _ := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        have f0 : (0 : ℝ) < n.factorial := by positivity
        nlinarith

/-! ### The share of an order -/

lemma exp_le_one_add {x : ℝ} (h : |x| ≤ 1 / 2) : Real.exp (x - 2 * x ^ 2) ≤ 1 + x := by
  have hx := abs_le.mp h
  have pos : 0 < 1 + x := by linarith
  rw [← Real.le_log_iff_exp_le pos]
  refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos)
  have e : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  rw [e, le_div_iff₀ pos]
  nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 + 2 * x)]

lemma one_add_sum_le {s : Finset ℕ} {x : ℕ → ℝ} (h : ∀ i ∈ s, |x i| ≤ 1 / 2) :
    1 + ∑ i ∈ s, x i - 2 * ∑ i ∈ s, x i ^ 2 ≤ ∏ i ∈ s, (1 + x i) := by
  refine le_trans ?_ (prod_le_prod₀ (fun i _ => (Real.exp_pos _).le) fun i hi => exp_le_one_add (h i hi))
  rw [← Real.exp_sum, sum_sub_distrib, ← mul_sum]
  linarith [Real.add_one_le_exp (∑ i ∈ s, x i - 2 * ∑ i ∈ s, x i ^ 2)]

/-- To first order the share of an order is off by what its descents are off their mean. -/
lemma mass_passes_near {n : ℕ} (hn : 0 < n) {r : ℕ} (big : 2 * n ≤ 2 ^ r) (q : Perm (Fin n)) :
    (1 + n / 2 ^ r * ∑ i ∈ range (n - 1), offMean n i q.symm - 2 * (n ^ 3 / 4 ^ r)) / n.factorial ≤
      (Dist.mass (powConv (singleRiffleLaw n) r) q : ℝ) := by
  rw [powConv_singleRiffleLaw_eq_gsrPermutationLaw n hn r, gsrPermutationLaw_mass]
  set d := descentCount n q.symm with hd
  have dn : d < n := descentCount_lt n hn q.symm
  have a0 : (0 : ℝ) < 2 ^ r := by positivity
  have big' : (2 * n : ℝ) ≤ 2 ^ r := by exact_mod_cast big
  let x : ℕ → ℝ := fun j => (n - 1 - d - j) / 2 ^ r
  have small : ∀ j ∈ range n, |x j| ≤ n / 2 ^ r := fun j hj => by
    have hj : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast mem_range.mp hj
    have hd : ((d + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast dn
    push_cast at hj hd
    rw [abs_div, abs_of_pos a0]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) a0.le <;>
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have half : (n / 2 ^ r : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith
  have prod := one_add_sum_le fun j hj => (small j hj).trans half
  -- the product
  have e : (((2 ^ r + n - 1 - d).choose n : ℕ) : ℝ) * n.factorial = (2 ^ r) ^ n * ∏ j ∈ range n, (1 + x j) := by
    rw [mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show ((2 : ℝ) ^ r) ^ n = ∏ _j ∈ range n, (2 : ℝ) ^ r by rw [prod_const, card_range], ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    simp only [x]; push_cast; field_simp; ring
  have first : ∑ j ∈ range n, x j = n / 2 ^ r * ∑ i ∈ range (n - 1), offMean n i q.symm := by
    have g : (∑ j ∈ range n, (j : ℝ)) = n * (n - 1) / 2 := by
      have := Finset.sum_range_id_mul_two n
      have : ((∑ j ∈ range n, j : ℕ) : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hn] at this; push_cast at this; linarith
    have t : ∑ i ∈ range (n - 1), offMean n i q.symm = (n - 1) / 2 - d := by
      simp only [offMean]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, hd, descentCount_eq, Nat.cast_sub hn]; push_cast; ring
    simp only [x]
    rw [← sum_div, sum_sub_distrib, g, t, sum_const, card_range, nsmul_eq_mul]; ring
  have second : ∑ j ∈ range n, x j ^ 2 ≤ n ^ 3 / 4 ^ r := by
    refine (sum_le_card_nsmul _ _ ((n / 2 ^ r) ^ 2 : ℝ) fun j hj => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (small j hj) 2
    · rw [card_range, nsmul_eq_mul, div_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num; ring
  rw [first] at prod
  have f0 : (0 : ℝ) < n.factorial := by positivity
  push_cast
  rw [div_le_div_iff₀ f0 (by positivity)]
  push_cast at e
  rw [e, mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **`r` riffles leave a pile of `n` cards within `2 t` of uniform once `n ^ 3 ≤ t ^ 2 4 ^ r`.** -/
theorem rifflePassTV_le_cube {n : ℕ} (hn : 0 < n) {r : ℕ} {t : ℚ} (t0 : 0 < t) (t1 : t ≤ 1 / 2)
    (h : (n ^ 3 : ℚ) ≤ t ^ 2 * 4 ^ r) : rifflePassTV n r ≤ 2 * t := by
  have t0' : (0 : ℝ) < t := by exact_mod_cast t0
  have t1' : (t : ℝ) ≤ 1 / 2 := by have := (Rat.cast_le (K := ℝ)).mpr t1; push_cast at this; exact this
  have h' : (n ^ 3 : ℝ) ≤ t ^ 2 * 4 ^ r := by exact_mod_cast h
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have pw : (4 : ℝ) ^ r = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have a0 : (0 : ℝ) < 2 ^ r := by positivity
  have f0 : (0 : ℝ) < n.factorial := by positivity
  have cube : (n ^ 3 / 4 ^ r : ℝ) ≤ t ^ 2 := by rw [div_le_iff₀ (by positivity)]; exact h'
  have big : 2 * n ≤ 2 ^ r := by
    have : ((2 * n : ℕ) : ℝ) ≤ (2 ^ r : ℕ) := by
      push_cast
      refine le_of_sq_le_sq ?_ a0.le
      rw [← pw]
      have : (t : ℝ) ^ 2 ≤ 1 / 4 := by nlinarith
      have p4 : (0 : ℝ) < 4 ^ r := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this p4.le, mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr n1)]
    exact_mod_cast this
  rw [rifflePassTV_eq_tv n hn]
  set P := powConv (singleRiffleLaw n) r
  let y : Perm (Fin n) → ℝ := fun q => ∑ i ∈ range (n - 1), offMean n i q.symm
  let η : Perm (Fin n) → ℝ := fun q => (n / 2 ^ r * y q) ^ 2 / (2 * t) + t / 2 + 2 * t ^ 2
  have η0 : ∀ q, 0 ≤ η q := fun q => by positivity
  have unif : ∀ q, (Dist.mass (GSR.uniformDist (Perm (Fin n))) q : ℝ) = 1 / n.factorial := fun q => by
    rw [GSR.mass_uniformDist]; simp [Fintype.card_perm]
  have one : ∑ q, (Dist.mass P q : ℝ) = 1 := by exact_mod_cast P.sum_mass
  have each : ∀ q, |(Dist.mass P q : ℝ) - Dist.mass (GSR.uniformDist (Perm (Fin n))) q| ≤
      Dist.mass P q - 1 / n.factorial + 2 * (η q / n.factorial) := fun q => by
    have low := mass_passes_near hn big q
    have amgm : -(n / 2 ^ r * y q) ≤ (n / 2 ^ r * y q) ^ 2 / (2 * t) + t / 2 := by
      rw [← sub_nonneg]
      have : (n / 2 ^ r * y q) ^ 2 / (2 * t) + t / 2 - -(n / 2 ^ r * y q) = (n / 2 ^ r * y q + t) ^ 2 / (2 * t) := by
        field_simp; ring
      rw [this]; positivity
    have low : (1 - η q) / n.factorial ≤ (Dist.mass P q : ℝ) := by
      refine (div_le_div_of_nonneg_right ?_ f0.le).trans low
      simp only [η, y] at amgm ⊢; linarith
    rw [sub_div] at low
    have p : 0 ≤ η q / n.factorial := div_nonneg (η0 q) f0.le
    rw [unif, abs_le]
    constructor <;> linarith
  have total := sum_le_sum fun q (_ : q ∈ univ) => each q
  rw [sum_add_distrib, sum_sub_distrib, one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel f0.ne', ← mul_sum, ← sum_div] at total
  have mean : (∑ q, η q) / n.factorial ≤ 2 * t := by
    have sq : ∑ q, y q ^ 2 ≤ n.factorial * (3 / 4 * n) := by
      refine le_trans (le_of_eq ?_) (descents_square n)
      exact Equiv.sum_comp (Equiv.inv (Perm (Fin n))) fun q => (∑ i ∈ range (n - 1), offMean n i q) ^ 2
    have e : ∑ q, η q = (n / 2 ^ r) ^ 2 / (2 * t) * ∑ q, y q ^ 2 + n.factorial * (t / 2 + 2 * t ^ 2) := by
      simp only [η, add_assoc]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun q _ => by ring
    rw [e, div_le_iff₀ f0]
    have c : ((n / 2 ^ r) ^ 2 / (2 * t) * (n.factorial * (3 / 4 * n)) : ℝ) ≤ n.factorial * (3 / 8 * t) := by
      have : ((n / 2 ^ r) ^ 2 / (2 * t) * (n.factorial * (3 / 4 * n)) : ℝ) = n.factorial * (3 / 8 / t * (n ^ 3 / 4 ^ r)) := by
        rw [pw]; field_simp; ring
      rw [this]
      refine mul_le_mul_of_nonneg_left ?_ f0.le
      calc _ ≤ 3 / 8 / t * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_left cube (by positivity)
        _ = _ := by field_simp
    have := mul_le_mul_of_nonneg_left sq (by positivity : (0 : ℝ) ≤ (n / 2 ^ r) ^ 2 / (2 * t))
    have : (n.factorial * (t / 2 + 2 * t ^ 2) : ℝ) ≤ n.factorial * (3 / 2 * t) := by
      refine mul_le_mul_of_nonneg_left ?_ f0.le
      nlinarith
    nlinarith [mul_pos f0 t0']
  have : ((Dist.tv P (GSR.uniformDist (Perm (Fin n))) : ℚ) : ℝ) ≤ 2 * t := by
    simp only [Dist.tv, vectorTV]
    push_cast
    linarith
  exact_mod_cast this

/-- Riffles of each pile that are enough for a distance `2 ^ -j` or so, for a deck of at most `2 ^ (L + 1)` cards. -/
def riffles (L j : ℕ) : ℕ := (3 * L + 4) / 2 + j

lemma riffles_le (L j : ℕ) : (riffles L j : ℚ) ≤ 3 / 2 * L + 2 + j := by
  have : ((2 * ((3 * L + 4) / 2) : ℕ) : ℚ) ≤ (3 * L + 4 : ℕ) := by exact_mod_cast Nat.mul_div_le _ 2
  rw [riffles]; push_cast at this ⊢; linarith

lemma cube_le {N L : ℕ} (hL : L = Nat.log 2 (N - 1)) (j : ℕ) : (N ^ 3 : ℚ) ≤ (1 / 2 ^ j) ^ 2 * 4 ^ riffles L j := by
  have up : N ≤ 2 ^ (L + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N - 1)
    rw [← hL] at this; omega
  have up : (N : ℚ) ≤ 2 ^ (L + 1) := by exact_mod_cast up
  have e : ((1 / 2 ^ j) ^ 2 * 4 ^ riffles L j : ℚ) = 2 ^ (2 * ((3 * L + 4) / 2)) := by
    rw [riffles, pow_add, pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num, one_div, inv_pow, ← pow_mul, mul_comm j 2, pow_mul,
      show (2 : ℚ) ^ 2 = 4 by norm_num]
    field_simp
  rw [e]
  calc _ ≤ (2 ^ (L + 1) : ℚ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg N) up 3
    _ = 2 ^ ((L + 1) * 3) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A script that only riffles its deck has the distance of the riffles. -/
lemma riffles_tv_eq (r : ι) {n : ℕ} (h2 : 2 ≤ n) (m : ℕ) : Script.tv n (List.replicate m (.riffle r)) r r ≤ (rifflePassTV n m : ℚ) := by
  have legal := riffles_legal (cap := n) r h2 le_rfl m (l := (List.range n).map some) (by simp)
  have plays : Script.Plays n n (List.replicate m (.riffle r)) r r := ⟨legal.1, legal.2⟩
  have hn : 0 < n := by omega
  refine plays.tv_le fun E _ => ?_
  have start : newDeck n r r = List.ofFn (Fin.val : Fin n → ℕ) := by
    rw [newDeck, onePile_same]; exact List.ext_getElem (by simp) (by simp)
  rw [expect_passes r m _ _ _ start, ex, rifflePassTV_eq_tv n hn]
  simp only [update_self]
  set P := powConv (singleRiffleLaw n) m
  have unif : ∀ q, (Dist.mass (GSR.uniformDist (Perm (Fin n))) q : ℝ) = 1 / n.factorial := fun q => by
    rw [GSR.mass_uniformDist]; simp [Fintype.card_perm]
  have f0 : (0 : ℝ) < n.factorial := by positivity
  have one : ∑ q, (Dist.mass P q : ℝ) = 1 := by exact_mod_cast P.sum_mass
  have bal : ∑ q, (1 / n.factorial - (Dist.mass P q : ℝ)) = 0 := by
    rw [sum_sub_distrib, one, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel f0.ne', sub_self]
  rw [sub_le_comm]
  calc _ = ∑ σ : Perm (Fin n), (1 / n.factorial - (Dist.mass P σ : ℝ)) * (if E (deck σ) then (1 : ℝ) else 0) := by
        simp only [sub_mul, sum_sub_distrib, ← mul_sum, sum_boole]
        rw [one_div_mul_eq_div]; rfl
    _ ≤ ∑ σ : Perm (Fin n), (|(Dist.mass P σ : ℝ) - Dist.mass (GSR.uniformDist (Perm (Fin n))) σ| + (1 / n.factorial - (Dist.mass P σ : ℝ))) / 2 := by
        refine sum_le_sum fun σ _ => ?_
        rw [unif]
        have := neg_abs_le ((Dist.mass P σ : ℝ) - 1 / n.factorial)
        have := le_abs_self ((Dist.mass P σ : ℝ) - 1 / n.factorial)
        split_ifs <;> linarith
    _ = _ := by
        rw [← sum_div, sum_add_distrib, bal, add_zero]
        simp only [Dist.tv, vectorTV]
        push_cast
        ring

end Shufflemath.HumanTime
