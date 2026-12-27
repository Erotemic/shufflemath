module

public import Shufflemath.HumanTime.BigSpaces
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

@[expose] public section

/-!
# How many independent statistics can a high degree support?

In a space closed under renaming cards, a nonzero Young symmetrizer gives two
nonzero statistics. After the column sum the statistic alternates on the first
column. After the row sum it is symmetric on the first row. These are generally
different vectors. The number of piles bounds the column and the degree bounds
the row. This restricts the shapes in TauCeti's dimension formula.
-/

namespace Shufflemath.HumanTime

open Finset Equiv TauCeti TauCeti.YoungTableau

variable {N p cap : ℕ} {V : Submodule ℝ (Perm (Fin N) → ℝ)} {u : Fin N → Fin p}

/-- Rename the cards on the right, leaving the colours of the places fixed. -/
noncomputable def Renames.action (h : Renames V) : Representation ℝ (Perm (Fin N)) V where
  toFun π :=
    { toFun f := ⟨fun σ => f.val (σ * π), h _ f.2 π⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext f σ
    change f.val (σ * 1) = f.val σ
    rw [mul_one]
  map_mul' π τ := by
    ext f σ
    change f.val (σ * (π * τ)) = f.val (σ * π * τ)
    rw [mul_assoc]

/-- At a deck where an alternating statistic is nonzero, its distinguished
cards must all lie in different piles. -/
theorem Turns.card_le {G : Finset (Fin N)} {f : Perm (Fin N) → ℝ}
    (turn : Turns G f) (col : Coloured u f) (ne : f ≠ 0) : #G ≤ p := by
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp ne
  rw [← Fintype.card_fin p, ← card_univ]
  refine card_le_card_of_injOn (fun i => u (σ i)) (fun _ _ => mem_univ _) ?_
  intro i hi j hj eq
  change u (σ i) = u (σ j) at eq
  by_contra ij
  have same : f (σ * swap i j) = f σ := by
    rw [Equiv.mul_swap_eq_swap_mul]
    apply col
    intro x
    by_cases xi : x = σ i
    · rw [xi, swap_apply_left, eq]
    by_cases xj : x = σ j
    · rw [xj, swap_apply_right, eq]
    rw [swap_apply_of_ne_of_ne xi xj]
  exact hσ (by change f σ = 0; linarith [turn i hi j hj ij σ])

private theorem shape_bounds (h : Renames V) (col : ∀ f ∈ V, Coloured u f)
    (few : ∀ f ∈ V, ∀ F, cap < #F → Alike F f → f = 0)
    {D : YoungDiagram} (e : Fin D.card ≃ Fin N) (t : YoungTableau D) (v : V)
    (vn : (Representation.asAlgebraHom (h.action.comp e.permCongrHom.toMonoidHom)
      (youngSymmetrizerOver ℝ t)) v ≠ 0) :
    D.rowLen 0 ≤ cap ∧ D.colLen 0 ≤ p := by
  let ρ : Representation ℝ (Perm (Fin D.card)) V := h.action.comp e.permCongrHom.toMonoidHom
  let φ := MonoidAlgebra.mapAlgHom (Perm (Fin D.card)) (Algebra.ofId ℚ ℝ)
  let y := ρ.asAlgebraHom (φ (columnAntisymmetrizer (R := ℚ) t)) v
  let x := ρ.asAlgebraHom (φ (rowSymmetrizer (R := ℚ) t)) y
  rw [youngSymmetrizerOver_def, youngSymmetrizer_def, map_mul, map_mul, mul_apply_eq_comp] at vn
  have hx : x ≠ 0 := vn
  have hy : y ≠ 0 := fun z => hx (by unfold x; rw [z, map_zero])
  have act (i j : Fin D.card) (w : V) (σ : Perm (Fin N)) :
      (ρ (swap i j) w).val σ = w.val (σ * swap (e i) (e j)) := by
    change w.val (σ * ((e.symm.trans (swap i j)).trans e)) = _
    rw [Equiv.symm_trans_swap_trans]
  constructor
  · let F := (univ.filter fun i => rowIndex t i = 0).map e.toEmbedding
    have size : #F = D.rowLen 0 := by rw [card_map, card_filter_rowIndex_eq]
    by_contra! big
    refine hx (Subtype.ext (few _ x.2 F (size.symm ▸ big) ?_))
    intro a ha b hb σ
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    have r := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have eq := congrArg φ (mul_rowSymmetrizer_left (R := ℚ) t ⟨swap i j, swap_mem_rowSubgroup r⟩)
    rw [map_mul, MonoidAlgebra.mapAlgHom_single, map_one] at eq
    have fixed : ρ (swap i j) x = x := by
      unfold x
      rw [← ρ.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul, eq]
    exact (act i j x σ).symm.trans (congrArg (fun w : V => w.val σ) fixed)
  · let G := (univ.filter fun i => colIndex t i = 0).map e.toEmbedding
    have size : #G = D.colLen 0 := by rw [card_map, card_filter_colIndex_eq]
    rw [← size]
    refine Turns.card_le ?_ (col _ y.2) (fun z => hy (Subtype.ext z))
    intro a ha b hb ab σ
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    have ij : i ≠ j := fun h => ab (congrArg e h)
    have c := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    have eq := mul_columnAntisymmetrizer_left (R := ℚ) t ⟨swap i j, swap_mem_colSubgroup c⟩
    simp only [Perm.sign_swap ij, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul] at eq
    have eq' := congrArg φ eq
    rw [map_mul, MonoidAlgebra.mapAlgHom_single, map_one, map_neg] at eq'
    have neg : ρ (swap i j) y = -y := by
      unfold y
      rw [← ρ.asAlgebraHom_single_one, ← mul_apply_eq_comp, ← map_mul, eq', map_neg]
      rfl
    exact (act i j y σ).symm.trans (congrArg (fun w : V => w.val σ) neg)

/-- A Specht dimension contributing to this space. The two side constraints
can also be used with more precise dimension estimates. -/
theorem Renames.exists_shape (h : Renames V) (ne : V ≠ ⊥) (col : ∀ f ∈ V, Coloured u f)
    (few : ∀ f ∈ V, ∀ F, cap < #F → Alike F f → f = 0) :
    ∃ μ : N.Partition, (YoungDiagram.ofPartition μ).rowLen 0 ≤ cap ∧
      (YoungDiagram.ofPartition μ).colLen 0 ≤ p ∧
      Module.finrank ℚ (spechtModule (R := ℚ) μ) ≤ Module.finrank ℝ V := by
  classical
  have decomp := h.action.finrank_eq_sum_finrank_spechtModule_mul_finrank_range
  have pos := Submodule.one_le_finrank_iff.mpr ne
  rw [decomp] at pos
  obtain ⟨μ, hm, hμ⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt pos)
  have hr := right_ne_zero_of_mul hμ
  obtain ⟨_, ⟨v, rfl⟩, vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (Nat.pos_of_ne_zero hr))
  rw [Nat.Partition.youngSymmetrizer_def, Representation.asAlgebraHom_domCongr] at vn
  obtain ⟨row, column⟩ := shape_bounds h col few _ _ _ vn
  refine ⟨μ, row, column, ?_⟩
  rw [decomp]
  refine (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hr)).trans ?_
  apply single_le_sum _ hm
  exact fun _ _ => Nat.zero_le _

/-- For an increasing sequence of factors it suffices to test the longest row.
This version uses integers throughout, including the comparison of means. -/
lemma ascFactorial_le_pow_of_le {b m : ℕ} (fit : p.ascFactorial cap ≤ b ^ cap)
    (le : m ≤ cap) : p.ascFactorial m ≤ b ^ m := by
  induction cap with
  | zero => rwa [show m = 0 by omega]
  | succ c ih =>
    by_cases endrow : m = c + 1
    · rwa [endrow]
    refine ih ?_ (by omega)
    by_cases small : p + c ≤ b
    · rw [Nat.ascFactorial_eq_prod_range]
      calc
        _ ≤ ∏ _ ∈ range c, b := by
          apply prod_le_prod
          intro j hj
          have := mem_range.mp hj
          omega
        _ = _ := by simp
    · rw [Nat.ascFactorial_succ, pow_succ'] at fit
      exact Nat.le_of_mul_le_mul_left
        (fit.trans (Nat.mul_le_mul_right _ (by omega : b ≤ p + c))) (by omega)

/-- Each row of length m contributes at most p(p+1)…(p+m-1) to the
hook product. A single integer comparison bounds all the rows at once. -/
theorem hook_product_le {b : ℕ} (D : YoungDiagram) (row : D.rowLen 0 ≤ cap)
    (column : D.colLen 0 ≤ p) (hp : 0 < p) (fit : p.ascFactorial cap ≤ b ^ cap) :
    ∏ c ∈ D.cells, D.hookLength c ≤ b ^ D.card := by
  rw [D.prod_cells_eq_prod_range column, D.card_eq_sum_range_rowLen column, ← prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  refine le_trans ?_ (ascFactorial_le_pow_of_le fit ((D.rowLen_anti 0 i (Nat.zero_le _)).trans row))
  rw [Nat.ascFactorial_eq_prod_range, ← prod_range_reflect (fun j => p + j) (D.rowLen i)]
  apply prod_le_prod
  intro j hj
  simp only [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def]
  have := (D.colLen_anti 0 j (Nat.zero_le _)).trans column
  have := mem_range.mp hj
  omega

/-- Dimension bound without enumerating partitions. -/
theorem Renames.factorial_le (h : Renames V) (ne : V ≠ ⊥) (col : ∀ f ∈ V, Coloured u f)
    (few : ∀ f ∈ V, ∀ F, cap < #F → Alike F f → f = 0)
    {b : ℕ} (hp : 0 < p) (fit : p.ascFactorial cap ≤ b ^ cap) :
    N.factorial ≤ Module.finrank ℝ V * b ^ N := by
  obtain ⟨μ, row, column, dim⟩ := h.exists_shape ne col few
  have bound := hook_product_le _ row column hp fit
  rw [YoungDiagram.card_ofPartition] at bound
  rw [← finrank_spechtModule_mul_prod_hookLength (R := ℚ) μ]
  exact Nat.mul_le_mul dim bound

/-- Use the trace on the whole deck once a clean statistic distinguishes
at least `N - cap` cards. This estimate needs no table of recursive bounds. -/
theorem Fair.eigen_hook {B : Module.End ℝ (Perm (Fin N) → ℝ)} (h : Fair B)
    {a r : ℝ} {b : ℕ} (hp : 0 < p) (fit : p.ascFactorial cap ≤ b ^ cap)
    (col : ∀ f ∈ Module.End.eigenspace B a, Coloured u f)
    {S : Finset (Fin N)} (hc : N ≤ #S + cap) (tr : TraceLe B univ r)
    (ne : Module.End.eigenspace B a ⊓ cleans S ≠ ⊥) :
    a ^ 2 * N.factorial ≤ r * b ^ N := by
  obtain ⟨W, sub, nw, ren, few⟩ := h.degree_space (card_le_univ S) hc ne
  have hW : Renames W := fun f hf π => ren f hf π (by simp)
  have dim := hW.factorial_le nw (fun f hf => col f (sub hf).1) few hp fit
  have le := dim.trans (Nat.mul_le_mul_right _ (Submodule.finrank_mono sub))
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr le) (sq_nonneg a)) ?_
  rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tr.one a) (by positivity)

end Shufflemath.HumanTime
