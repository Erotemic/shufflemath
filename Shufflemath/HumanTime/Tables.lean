module

public import Shufflemath.HumanTime.Rounds
public import Shufflemath.HumanTime.Words

@[expose] public section

/-!
# The traces of a route given by a symmetric table

`T i j` cards go from pile `i` to pile `j`; all piles have `s` cards.  The trace of the square
of one round on the statistics of `J` cards is at most `total weight J / s! ^ (2 p)`
(`trace_table`), and `gen_weight` writes that total as a coefficient of a product of `p`
polynomials.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Polynomial

variable {N p s : ℕ} {u : Fin N → Fin p} {T : Fin p → Fin p → ℕ}

/-- Weight of a word of pairs of piles, by its letter counts. -/
def rowWeight (s : ℕ) (T : Fin p → Fin p → ℕ) (i : Fin p) (k : Fin p × Fin p → ℕ) : ℕ :=
  (s - ∑ a ∈ univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩, k a).factorial ^ 2 *
    ∏ j, (T i j).descFactorial (k (i, j)) ^ 2

def weight (s : ℕ) (T : Fin p → Fin p → ℕ) (k : Fin p × Fin p → ℕ) : ℕ := ∏ i, rowWeight s T i k

lemma inv_desc_le (s r : ℕ) : ((s.descFactorial r : ℝ))⁻¹ ≤ (s - r).factorial / s.factorial := by
  by_cases h : r ≤ s
  · rw [← Nat.factorial_mul_descFactorial h]
    push_cast
    have : ((s - r).factorial : ℝ) ≠ 0 := by positivity
    have : ((s.descFactorial r : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr h).ne'
    field_simp; exact le_rfl
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp; positivity

lemma want_paint {C : Type*} [DecidableEq C] (S : Finset (Fin N)) (a : C) (x : S → C) (b : C) :
    want S (paint S a x) b = counts x b := by
  rw [want, counts, ← card_map (Function.Embedding.subtype _)]
  congr 1; ext c
  rw [Finset.mem_filter, Finset.mem_map]
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨⟨c, hc⟩, Finset.mem_filter.mpr ⟨mem_univ _, by simpa [paint, hc] using h⟩, rfl⟩
  · rintro ⟨c, h, rfl⟩
    exact ⟨c.2, by simpa [paint] using (Finset.mem_filter.mp h).2⟩

lemma wears_paint_count (S : Finset (Fin N)) {C : Type*} [Fintype C] [DecidableEq C]
    (u : Fin N → C) (a : C) (x : S → C) : (wears u S (paint S a x) : ℝ) =
      (N - #S).factorial * ∏ b, ((room u b).descFactorial (counts x b) : ℝ) := by
  rw [count_colours]; push_cast; simp only [want_paint]

lemma counts_fst {X : Type*} [Fintype X] (v : X → Fin p × Fin p) (i : Fin p) :
    counts (fun x => (v x).1) i = ∑ j, counts v (i, j) := by
  simp only [counts]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (v x).2) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun j _ => congrArg Finset.card ?_
  ext x; simp [Prod.ext_iff]

lemma counts_snd {X : Type*} [Fintype X] (v : X → Fin p × Fin p) (j : Fin p) :
    counts (fun x => (v x).2) j = ∑ i, counts v (i, j) := by
  simp only [counts]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (v x).1) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun i _ => congrArg Finset.card ?_
  ext x; simp [Prod.ext_iff, and_comm]

/-- One side of the Cauchy–Schwarz bound. -/
lemma side_le (s : ℕ) (T : Fin p → Fin p → ℕ) (k : Fin p × Fin p → ℕ) :
    (∏ i, ∏ j, ((T i j).descFactorial (k (i, j)) : ℝ)) ^ 2 *
      (∏ i, ((s.descFactorial (∑ j, k (i, j)) : ℕ) : ℝ))⁻¹ ^ 2 ≤
      weight s T k / (s.factorial : ℝ) ^ (2 * p) := by
  have e : (weight s T k : ℝ) / (s.factorial : ℝ) ^ (2 * p) =
      (∏ i, ∏ j, ((T i j).descFactorial (k (i, j)) : ℝ)) ^ 2 *
        (∏ i, ((s - ∑ j, k (i, j)).factorial : ℝ) / s.factorial) ^ 2 := by
    simp only [weight, rowWeight, sum_map, Function.Embedding.coeFn_mk]
    push_cast
    rw [prod_mul_distrib, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, div_pow,
      ← pow_mul, mul_comm p 2, ← prod_pow, ← prod_pow]
    simp only [← prod_pow]
    ring
  rw [e, ← prod_inv_distrib]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
    (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => inv_desc_le _ _) 2) (by positivity)

theorem trace_table {κ : Perm (Fin N)} (hκ : κ * κ = 1) (hroom : ∀ i, room u i = s)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) (sym : ∀ i j, T i j = T j i)
    (a₀ : Fin p) (S : Finset (Fin N)) :
    TraceLe (round u κ) S (total univ (weight s T) #S / (s.factorial : ℝ) ^ (2 * p) - 1) := by
  classical
  refine trace_colours (round_fair hκ) (round_coloured κ) (round_form κ) S a₀ ?_
  let e : (S → Fin p × Fin p) ≃ (S → Fin p) × (S → Fin p) := Equiv.arrowProdEquivProdArrow _ _ _
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  have F0 : ((N - #S).factorial : ℝ) ≠ 0 := by positivity
  have each : ∀ v : S → Fin p × Fin p,
      (#(univ.filter fun σ => Wears u S (paint S a₀ (e v).1) (κ * σ) ∧
        Wears u S (paint S a₀ (e v).2) σ) : ℝ) ^ 2 /
        (wears u S (paint S a₀ (e v).1) * wears u S (paint S a₀ (e v).2)) ≤
      (weight s T (counts v) + weight s T (counts v ∘ Equiv.prodComm _ _)) / 2 /
        (s.factorial : ℝ) ^ (2 * p) := by
    intro v
    have both : #(univ.filter fun σ => Wears u S (paint S a₀ (e v).1) (κ * σ) ∧
        Wears u S (paint S a₀ (e v).2) σ) =
        wears (fun x => (u (κ x), u x)) S (paint S (a₀, a₀) v) := by
      refine congrArg Finset.card (filter_congr fun σ _ => ?_)
      simp only [Wears, ← forall₂_and]
      refine forall₂_congr fun c hc => ?_
      simp only [paint, hc, dite_eq_left, Perm.mul_apply, Prod.ext_iff]
      rfl
    rw [both, wears_paint_count, wears_paint_count, wears_paint_count]
    simp only [hroom]
    have r1 : ∀ i, counts (e v).1 i = ∑ j, counts v (i, j) := counts_fst v
    have r2 : ∀ i, counts (e v).2 i = ∑ j, counts v (j, i) := counts_snd v
    simp only [r1, r2]
    set k := counts v
    rw [Fintype.prod_prod_type]
    simp only [hT]
    set P : ℝ := ∏ i, ∏ j, ((T i j).descFactorial (k (i, j)) : ℝ)
    set A : ℝ := ∏ i, ((s.descFactorial (∑ j, k (i, j)) : ℕ) : ℝ)
    set B : ℝ := ∏ i, ((s.descFactorial (∑ j, k (j, i)) : ℕ) : ℝ)
    have hA : P ^ 2 * A⁻¹ ^ 2 ≤ weight s T k / (s.factorial : ℝ) ^ (2 * p) := side_le s T k
    have hB : P ^ 2 * B⁻¹ ^ 2 ≤ weight s T (k ∘ Equiv.prodComm _ _) / (s.factorial : ℝ) ^ (2 * p) := by
      have := side_le s T (k ∘ Equiv.prodComm _ _)
      have q : ∏ i, ∏ j, ((T i j).descFactorial ((k ∘ Equiv.prodComm _ _) (i, j)) : ℝ) = P := by
        rw [prod_comm]
        exact prod_congr rfl fun i _ => prod_congr rfl fun j _ => by rw [sym j i]; rfl
      rw [q] at this
      exact this
    calc _ = P ^ 2 * (A⁻¹ * B⁻¹) := by
          rw [mul_pow, mul_mul_mul_comm, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 F0),
            div_eq_mul_inv, mul_inv]
      _ ≤ P ^ 2 * ((A⁻¹ ^ 2 + B⁻¹ ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (A⁻¹ - B⁻¹)]) (sq_nonneg P)
      _ = (P ^ 2 * A⁻¹ ^ 2 + P ^ 2 * B⁻¹ ^ 2) / 2 := by ring
      _ ≤ _ := by rw [div_right_comm, add_div (weight s T k : ℝ)]; exact div_le_div_of_nonneg_right (add_le_add hA hB) two_pos.le
  refine (sum_le_sum fun v _ => each v).trans (le_of_eq ?_)
  have c := total_eq (X := S) (weight s T)
  rw [Fintype.card_coe] at c
  have c' := total_eq (X := S) fun k => weight s T (k ∘ Equiv.prodComm _ _)
  rw [Fintype.card_coe, total_comp] at c'
  rw [← sum_div, ← sum_div, sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← c, ← c']
  ring

/-! ### Generating functions -/

/-- One entry of the table. -/
noncomputable def cell (t : ℕ) : ℕ[X] :=
  ∑ k ∈ range (t + 1), C (t.choose k ^ 2 * k.factorial) * X ^ k

lemma cell_coeff (t k : ℕ) : t.descFactorial k ^ 2 = k.factorial * (cell t).coeff k := by
  simp only [cell, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma cell_degree (t : ℕ) : (cell t).natDegree ≤ t :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

/-- One row, from the coefficients `c` of the product of its cells. -/
noncomputable def rowPoly (s : ℕ) (c : ℕ → ℕ) : ℕ[X] :=
  ∑ n ∈ range (s + 1), C ((s - n).factorial ^ 2 * c n) * X ^ n

lemma gen_row (i : Fin p) (row : ∑ j, T i j = s) :
    Gen (univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩) (rowWeight s T i)
      (rowPoly s (∏ j, cell (T i j)).coeff) := by
  have cells : Gen (univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩)
      (fun k => ∏ j, (T i j).descFactorial (k (i, j)) ^ 2) (∏ j, cell (T i j)) := by
    have := gen_prod (univ : Finset (Fin p)) (A := fun j => {(i, j)})
      (W := fun j k => (T i j).descFactorial (k (i, j)) ^ 2) (P := fun j => cell (T i j))
      (fun a _ b _ h => by simpa using h)
      (fun j _ => gen_one (i, j) (c := fun m => (T i j).descFactorial m ^ 2) (cell_coeff _))
      (fun j _ b hb k => by rw [more_ne (Ne.symm (by simpa using hb))])
    convert this using 1
    ext x; simp [eq_comm]
  intro n
  rw [show rowWeight s T i = fun k => _ from rfl]
  simp only [rowWeight]
  rw [total_length _ fun m => (s - m).factorial ^ 2, cells n]
  simp only [rowPoly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split_ifs with h
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt]
    · simp
    · refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
      have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin p))) => cell_degree (T i j)
      omega

theorem gen_weight (row : ∀ i, ∑ j, T i j = s) :
    Gen univ (weight s T) (∏ i, rowPoly s (∏ j, cell (T i j)).coeff) := by
  have := gen_prod (univ : Finset (Fin p))
    (A := fun i => univ.map ⟨Prod.mk i, Prod.mk_right_injective i⟩) (W := rowWeight s T)
    (P := fun i => rowPoly s (∏ j, cell (T i j)).coeff)
    (fun a _ b _ h => by
      rw [disjoint_left]; rintro x hx hy
      obtain ⟨_, _, rfl⟩ := mem_map.mp hx
      obtain ⟨_, _, e⟩ := mem_map.mp hy
      exact h (congrArg Prod.fst e).symm)
    (fun i _ => gen_row i (row i))
    (fun i _ b hb k => by
      have ne : ∀ j, (i, j) ≠ b := fun j e => hb (mem_map.mpr ⟨j, mem_univ _, e⟩)
      simp only [rowWeight, sum_map, Function.Embedding.coeFn_mk, more_ne (ne _)])
  have all : (univ : Finset (Fin p)).biUnion
      (fun i => (univ : Finset (Fin p)).map ⟨Prod.mk i, Prod.mk_right_injective i⟩) = univ := by ext x; simp
  rw [all] at this
  exact this

/-! ### Values for the kernel -/

/-- `cell t` at `x`. -/
def cellVal (t x : ℕ) : ℕ := ∑ k ∈ range (t + 1), t.choose k ^ 2 * k.factorial * x ^ k

lemma cell_eval (t x : ℕ) : (cell t).eval x = cellVal t x := by
  simp [cell, cellVal, eval_finsetSum]

/-- `rowPoly` at `x`, the coefficients being digits of `v` to the base `w`. -/
def rowVal (s w v x : ℕ) : ℕ := ∑ n ∈ range (s + 1), (s - n).factorial ^ 2 * digit w v n * x ^ n

lemma row_eval {s w : ℕ} {P : ℕ[X]} (h : P.eval 1 < w) (x : ℕ) :
    (rowPoly s P.coeff).eval x = rowVal s w (P.eval w) x := by
  simp [rowPoly, rowVal, eval_finsetSum, coeff_eq h]

/-- Rational form of `overlap`. -/
def overlapQ (u J q : ℕ) : ℚ :=
  ∑ j ∈ range (min q (J - q) + 1), (q.choose j * (J - q).choose j : ℚ) / (u - q).choose j ^ 2

lemma overlap_cast (u J q : ℕ) : overlap u J q = (overlapQ u J q : ℝ) := by
  simp [overlap, overlapQ]

end Shufflemath.HumanTime
