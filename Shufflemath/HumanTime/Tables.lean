module

public import Shufflemath.HumanTime.Rounds
public import Shufflemath.HumanTime.Words

@[expose] public section

/-!
# The traces of a route given by a symmetric table

`T i j` cards go from pile `i` to pile `j`; all piles have `s` cards.  The trace of the square
of one round on the statistics of `J` cards is at most `total weight J / s! ^ (2 p)`
(`trace_table`), and `gen_weight` writes that total as a coefficient of a product of `p`
polynomials.  `eigen_one` bounds eigenvalues of statistics of one card by the table itself.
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

/-! ### One card -/

lemma sum_place (c : Fin N) (H : Fin N → ℝ) :
    (N : ℝ) * ∑ σ : Perm (Fin N), H (σ c) = Fintype.card (Perm (Fin N)) * ∑ x, H x := by
  have same : ∀ d, ∑ σ : Perm (Fin N), H (σ d) = ∑ σ : Perm (Fin N), H (σ c) := fun d => by
    rw [← Equiv.sum_comp (Equiv.mulRight (swap c d)) fun σ => H (σ d)]
    simp
  have each : ∀ σ : Perm (Fin N), ∑ d, H (σ d) = ∑ x, H x := fun σ => Equiv.sum_comp σ H
  calc _ = ∑ d : Fin N, ∑ σ : Perm (Fin N), H (σ d) := by simp [same]
    _ = _ := by rw [sum_comm]; simp [each]

/-- Statistics of one card see only the table: if all entries of its square are near `t`, their
eigenvalues are small. -/
theorem eigen_one {κ : Perm (Fin N)} (s0 : 0 < s) (hroom : ∀ i, room u i = s)
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) (sym : ∀ i j, T i j = T j i)
    {t b : ℤ} (hb : ∀ i, ∑ j, |∑ l, (T i l * T l j : ℤ) - t| ≤ b) {a : ℝ} (a0 : a ≠ 0)
    {S : Finset (Fin N)} (hS : #S = 1)
    (ne : Module.End.eigenspace (round u κ) a ⊓ cleans S ≠ ⊥) : a ^ 2 * (s : ℝ) ^ 2 ≤ b := by
  classical
  obtain ⟨c, rfl⟩ := card_eq_one.mp hS
  obtain ⟨g, ⟨hg, hc⟩, g0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have ev := Module.End.mem_eigenspace_iff.mp hg
  have col : Coloured u g := by
    have : g = a⁻¹ • round u κ g := by rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
    intro π hπ σ
    rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured κ g π hπ]
  have loc : g ∈ locals {c} := cleans_le le_rfl hc
  -- `g` is a function `φ` of the pile of `c`
  have pick : ∀ i, ∃ x, u x = i := fun i => by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < room u i by rw [hroom]; exact s0)
    exact ⟨x, (mem_filter.mp hx).2⟩
  choose x hx using pick
  set φ : Fin p → ℝ := fun i => g (swap c (x i))
  have val : ∀ σ, g σ = φ (u (σ c)) := fun σ => coloured_eq loc col fun d hd => by
    rw [mem_singleton.mp hd, swap_apply_left, hx]
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr fun z => by subst z; exact c.elim0
  have fact : (Fintype.card (Perm (Fin N)) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have s0' : (0 : ℝ) < s := Nat.cast_pos.mpr s0
  have by_pile : ∀ F : Fin p → ℝ, ∑ y, F (u y) = s * ∑ i, F i := fun F => by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := u) fun _ _ => mem_univ _, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], sum_const, nsmul_eq_mul, ← hroom i]
    rfl
  have mean0 : ∑ σ, g σ = 0 := by
    have := clean_orth hc (S' := ∅) (h := fun _ => 1) (fun _ _ _ _ _ => rfl) (by simp)
    simpa using this
  have zero : ∑ i, φ i = 0 := by
    have := sum_place c fun y => φ (u y)
    simp only [← val, mean0, by_pile, mul_zero] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h fact
    · exact (mul_eq_zero.mp h).resolve_left s0'.ne'
  -- one round is the table
  have step : ∀ i, a * (s * φ i) = ∑ j, (T i j : ℝ) * φ j := by
    intro i
    let I : Fin N → ℝ := fun y => if u y = i then 1 else 0
    have form := round_form κ g (fun σ => I (σ c)) col fun π hπ σ => by
      simp only [I, Perm.mul_apply, hπ]
    rw [ev, mean0, mul_zero, zero_div, sub_zero] at form
    simp only [Pi.smul_apply, smul_eq_mul, val, Perm.mul_apply] at form
    have l := sum_place c fun y => I y * (a * φ (u y))
    have r := sum_place c fun y => I y * φ (u (κ y))
    rw [form, r] at l
    have l := mul_left_cancel₀ fact l
    have e1 : ∑ y, I y * (a * φ (u y)) = a * (s * φ i) := by
      rw [by_pile fun j => (if j = i then 1 else 0) * (a * φ j)]
      simp; ring
    rw [← e1, ← l]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun y => u (κ y))
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2], ← sum_mul, sym, ← hT, room]
    congr 1
    rw [sum_boole, filter_filter]
    simp [Prod.ext_iff]
  -- the largest value
  have p0 : (univ : Finset (Fin p)).Nonempty := ⟨u c, mem_univ _⟩
  obtain ⟨k, -, hk⟩ := exists_max_image univ (fun i => |φ i|) p0
  have pos : 0 < |φ k| := by
    obtain ⟨σ, hσ⟩ := Function.ne_iff.mp g0
    rw [val] at hσ
    exact (abs_pos.mpr hσ).trans_le (hk _ (mem_univ _))
  have twice : a ^ 2 * (s : ℝ) ^ 2 * φ k = ∑ j, ((∑ l, (T k l * T l j : ℤ) - t : ℤ) : ℝ) * φ j := by
    have : ∑ j, ((∑ l, (T k l * T l j : ℤ) - t : ℤ) : ℝ) * φ j =
        ∑ l, (T k l : ℝ) * ∑ j, (T l j : ℝ) * φ j := by
      push_cast
      simp only [sub_mul, sum_sub_distrib, ← mul_sum, zero, mul_zero, sub_zero, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun l _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [this]
    simp only [← step]
    rw [show ∑ l, (T k l : ℝ) * (a * (s * φ l)) = a * s * ∑ l, (T k l : ℝ) * φ l by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, ← step]
    ring
  refine le_of_mul_le_mul_right ?_ pos
  calc a ^ 2 * (s : ℝ) ^ 2 * |φ k| = |a ^ 2 * (s : ℝ) ^ 2 * φ k| := by
        rw [abs_mul, abs_of_nonneg (a := a ^ 2 * (s : ℝ) ^ 2) (by positivity)]
    _ ≤ ∑ j, |((∑ l, (T k l * T l j : ℤ) - t : ℤ) : ℝ)| * |φ k| := by
        rw [twice]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hk j (mem_univ _)) (abs_nonneg _)
    _ ≤ b * |φ k| := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact_mod_cast hb k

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
