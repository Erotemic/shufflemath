module

public import Shufflemath.HumanTime.PairTrace
public import Shufflemath.HumanTime.BlockTable
public import Mathlib.Algebra.MonoidAlgebra.Basic

@[expose] public section

/-!
# Evaluating the trace of two routes

If the first route stays inside groups of piles that look alike, the polynomial of `side_le_coeff` is a power of one for
a single group (`paths_group`).  That is a sum over the exponentials of the piles of a group; only how often each one
occurs matters, and `multi` runs through these multisets in a way the kernel is fast at.
-/

namespace Shufflemath.HumanTime

open Finset Equiv Polynomial

variable {C L G H : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Fintype G] [DecidableEq G]
  [Fintype H] [DecidableEq H]

/-- The polynomial of one group: `t h m` cards go from pile `h` to pile `m`, `Q m` stands for the cards that leave `m`. -/
noncomputable def blockPoly (s : ℕ) (t : H → H → ℕ) (Q : H → ℕ[X]) (c a : L → ℕ) : ℕ[X] :=
  ∑ l : H → L, Polynomial.C (∏ h, c (l h)) * ∏ m, midPoly s (∏ h, cellAt (t h m) (a (l h))) (Q m)

lemma cellAt_zero (a : ℕ) : cellAt 0 a = 1 := by simp [cellAt]

/-- The polynomial of all piles, from that of one group. -/
theorem paths_group (φ : G × H ≃ C) {s : ℕ} {T T' : C → C → ℕ} {t : H → H → ℕ} {Q : H → ℕ[X]}
    (hT : ∀ g h g' h', T (φ (g, h)) (φ (g', h')) = if g = g' then t h h' else 0)
    (hQ : ∀ g h, ∏ j, cell (T' j (φ (g, h))) = Q h) (c a : L → ℕ) :
    ∑ l : C → L, Polynomial.C (∏ i, c (l i)) * paths (fun _ => s) T T' (fun i => a (l i)) =
      blockPoly s t Q c a ^ Fintype.card G := by
  let e : (G → H → L) ≃ (C → L) := (Equiv.curry G H L).symm.trans (φ.arrowCongr (Equiv.refl L))
  have at_e : ∀ l g h, e l (φ (g, h)) = l g h := fun l g h => by simp [e, Equiv.arrowCongr]
  rw [← e.sum_comp, ← card_univ, ← prod_const, blockPoly, Fintype.prod_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [← φ.prod_comp, Fintype.prod_prod_type, map_prod]
  simp only [at_e]
  rw [prod_mul_distrib, paths, ← φ.prod_comp, Fintype.prod_prod_type]
  refine congrArg _ (prod_congr rfl fun g _ => prod_congr rfl fun m _ => ?_)
  rw [hQ, ← φ.prod_comp, Fintype.prod_prod_type]
  congr 1
  rw [prod_eq_single g (fun g' _ ne => prod_eq_one fun h _ => by rw [hT, ite_eq_right ne, cellAt_zero]) (by simp)]
  exact prod_congr rfl fun h _ => by rw [hT, ite_eq_left rfl, at_e]

/-! ### Multisets -/

/-- Values `v` with multiplicities. -/
abbrev Values := MonoidAlgebra ℕ (ℕ × ℕ)

/-- `f`, summed over the values. -/
noncomputable def sumOver (f : ℕ × ℕ → ℕ) : Values →+ ℕ :=
  (Finsupp.liftAddHom fun v => AddMonoidHom.mulRight (f v)).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

lemma sumOver_single (f : ℕ × ℕ → ℕ) (v : ℕ × ℕ) (c : ℕ) : sumOver f (MonoidAlgebra.single v c) = c * f v :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- A sum over functions, as a product of values. -/
lemma sum_functions (f : ℕ × ℕ → ℕ) (c : L → ℕ) (v : H → L → ℕ × ℕ) :
    ∑ l : H → L, (∏ h, c (l h)) * f (∏ h, v h (l h)) = sumOver f (∏ h, ∑ l, MonoidAlgebra.single (v h l) (c l)) := by
  rw [Fintype.prod_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  have : ∀ s : Finset H, ∏ h ∈ s, (MonoidAlgebra.single (v h (l h)) (c (l h)) : Values) =
      MonoidAlgebra.single (∏ h ∈ s, v h (l h)) (∏ h ∈ s, c (l h)) := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert h s hs ih => rw [prod_insert hs, prod_insert hs, prod_insert hs, ih, MonoidAlgebra.single_mul_single]
  rw [this, sumOver_single]

/-- `f`, summed over all products of `n` of the values `ls` and `(x, y)`: by how often each one occurs. -/
def multi (f : ℕ → ℕ → ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], n, x, y => cond (Nat.beq n 0) (f x y) 0
  | v :: ls, n, x, y => ∑ m ∈ range (n + 1), n.choose m * v.1 ^ m *
      BlockTable.force (x * v.2.1 ^ m) fun x => BlockTable.force (y * v.2.2 ^ m) fun y => multi f ls (n - m) x y

noncomputable def valuesOf (ls : List (ℕ × ℕ × ℕ)) : Values := (ls.map fun v => MonoidAlgebra.single v.2 v.1).sum

lemma multi_eq (f : ℕ → ℕ → ℕ) (ls : List (ℕ × ℕ × ℕ)) (n x y : ℕ) : multi f ls n x y =
    sumOver (fun v => f v.1 v.2) (MonoidAlgebra.single (x, y) 1 * valuesOf ls ^ n) := by
  induction ls generalizing n x y with
  | nil =>
    rcases n with _ | n
    · rw [pow_zero, mul_one, sumOver_single, one_mul]; rfl
    · simp [multi, valuesOf]
  | cons v ls ih =>
    rw [multi, valuesOf, List.map_cons, List.sum_cons, ← valuesOf, add_pow, mul_sum, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [BlockTable.force_eq, BlockTable.force_eq, ih]
    have : (MonoidAlgebra.single (x, y) 1 * (MonoidAlgebra.single v.2 v.1 ^ m * valuesOf ls ^ (n - m) * (n.choose m : Values)) : Values) =
        (n.choose m * v.1 ^ m) • (MonoidAlgebra.single (x * v.2.1 ^ m, y * v.2.2 ^ m) 1 * valuesOf ls ^ (n - m)) := by
      rw [MonoidAlgebra.single_pow, ← smul_mul_assoc, MonoidAlgebra.smul_single, mul_comm _ (n.choose m : Values), ← nsmul_eq_mul,
        mul_smul_comm, ← mul_assoc, MonoidAlgebra.single_mul_single, ← smul_mul_assoc, MonoidAlgebra.smul_single]
      simp [Prod.mul_def, Prod.pow_def]
    rw [this, map_nsmul, smul_eq_mul]

/-- Two kinds of factors, `n` and `n'` of them. -/
lemma multi_two (f : ℕ → ℕ → ℕ) (ls ls' : List (ℕ × ℕ × ℕ)) (n n' : ℕ) :
    multi (multi f ls' n') ls n 1 1 = sumOver (fun v => f v.1 v.2) (valuesOf ls ^ n * valuesOf ls' ^ n') := by
  have lin : ∀ x : Values, sumOver (fun v => multi f ls' n' v.1 v.2) x = sumOver (fun v => f v.1 v.2) (x * valuesOf ls' ^ n') := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero, map_zero]
    | add x y hx hy => rw [map_add, hx, hy, ← map_add, add_mul]
    | single v c =>
      have e : (MonoidAlgebra.single v c : Values) = c • MonoidAlgebra.single v 1 := by simp
      refine (sumOver_single _ v c).trans ?_
      change _ = sumOver _ (MonoidAlgebra.single v c * _)
      rw [e, smul_mul_assoc, map_nsmul, multi_eq, smul_eq_mul]
  rw [multi_eq, lin]
  congr 1
  rw [show (MonoidAlgebra.single ((1 : ℕ), (1 : ℕ)) 1 : Values) = 1 from rfl, one_mul]

/-! ### Values -/

/-- `cellAt` at `x`. -/
def cellAtVal (t a x : ℕ) : ℕ := ∑ k ∈ range (t + 1), t.choose k ^ 2 * k.factorial * a ^ k * x ^ k

lemma cellAt_eval (t a x : ℕ) : (cellAt t a).eval x = cellAtVal t a x := by simp [cellAt, cellAtVal, eval_finsetSum]

/-- Numbers `q`, times the digits of `P` to the base `w`, times powers of `x`. -/
def midVal (w x : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | q :: qs, P => q * (P % w) + x * BlockTable.force (P / w) (midVal w x qs)

lemma midVal_eq (w x : ℕ) (g : ℕ → ℕ) (n b P : ℕ) : midVal w x ((List.range' b n).map g) P =
    ∑ r ∈ range n, g (b + r) * digit w P r * x ^ r := by
  induction n generalizing b P with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, midVal, BlockTable.force_eq, ih, sum_range_succ', mul_sum, add_comm]
    refine congrArg₂ (· + ·) (sum_congr rfl fun r _ => ?_) (by simp [digit])
    rw [digit, digit, pow_succ' w, ← Nat.div_div_eq_div_mul, show b + 1 + r = b + (r + 1) by ring]; ring

/-- What the kernel multiplies the digits of a middle pile with. -/
def midList (s w Q : ℕ) : List ℕ := (List.range' 0 (s + 1)).map fun r => (s - r).factorial ^ 2 * (r.factorial * digit w Q r)

lemma mid_eval {s w x : ℕ} {P Q : ℕ[X]} (hP : P.eval 1 < w) (hQ : Q.eval 1 < w) :
    (midPoly s P Q).eval x = midVal w x (midList s w (Q.eval w)) (P.eval w) := by
  rw [midList, midVal_eq]
  simp only [midPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, zero_add]
  exact sum_congr rfl fun r _ => by rw [coeff_eq hP, coeff_eq hQ]; ring

/-- The polynomial of a group, at `x`. -/
theorem block_eval {s w x β : ℕ} {t : H → H → ℕ} {Q : H → ℕ[X]} {c a : L → ℕ} (hβ : ∀ h m l, cellAtVal (t h m) (a l) 1 ≤ β)
    (small : β ^ Fintype.card H < w) (hQ : ∀ m, (Q m).eval 1 < w) : (blockPoly s t Q c a).eval x =
      ∑ l : H → L, (∏ h, c (l h)) * ∏ m, midVal w x (midList s w ((Q m).eval w)) (∏ h, cellAtVal (t h m) (a (l h)) w) := by
  rw [blockPoly, eval_finsetSum]
  refine sum_congr rfl fun l _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  refine congrArg _ (prod_congr rfl fun m _ => ?_)
  rw [mid_eval _ (hQ m), eval_prod]
  · simp only [cellAt_eval]
  · rw [eval_prod]
    refine lt_of_le_of_lt (prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun h _ => ?_) (by rwa [prod_const, card_univ])
    rw [cellAt_eval]; exact hβ _ _ _

lemma midPoly_degree (s : ℕ) (P Q : ℕ[X]) : (midPoly s P Q).natDegree ≤ s :=
  natDegree_sum_le_of_forall_le _ _ fun _ hk => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

lemma blockPoly_degree {s : ℕ} {t : H → H → ℕ} {Q : H → ℕ[X]} {c a : L → ℕ} :
    (blockPoly s t Q c a).natDegree ≤ Fintype.card H * s := by
  refine natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  exact (sum_le_sum fun m _ => midPoly_degree s _ (Q m)).trans (by simp)

/-- The value at `x`, from the value `P` at a base `w` above all coefficients. -/
def repack (w x d P : ℕ) : ℕ := midVal w x ((List.range' 0 (d + 1)).map fun _ => 1) P

lemma repack_eq {P : ℕ[X]} {w d : ℕ} (hP : P.eval 1 < w) (deg : P.natDegree ≤ d) (x : ℕ) :
    P.eval x = repack w x d (P.eval w) := by
  rw [repack, midVal_eq, eval_eq_sum_range' (Nat.lt_succ_iff.mpr deg)]
  exact sum_congr rfl fun r _ => by rw [coeff_eq hP, one_mul]

end Shufflemath.HumanTime
