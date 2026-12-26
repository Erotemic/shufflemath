module

public import Shufflemath.HumanTime.Alternate
public import Shufflemath.HumanTime.Tables

@[expose] public section

/-!
# The trace of two routes in turn

The first route deals `T i m` cards of pile `i` to pile `m`, the second one `T' m j` of pile `m` to pile `j`.  If a card's
first and last pile determine the one in between (`grid`), the trace is one sum over paths `i, m, j` of the marked cards
(`pair_trace`).  Cauchy–Schwarz leaves the weights of the first and the middle piles (`halfTrace`), those of the first ones are
sums of a few exponentials, and what remains is a coefficient of a polynomial (`side_le_coeff`).
-/

namespace Shufflemath.HumanTime

open Finset Equiv Polynomial

variable {N : ℕ} {C : Type*} [Fintype C] [DecidableEq C] {u : Fin N → C} {κ κ' : Perm (Fin N)}

omit [Fintype C] in
lemma TreatsAlike.local {T : Module.End ℝ (Perm (Fin N) → ℝ)} (h : TreatsAlike T) {S : Finset (Fin N)} {f : Perm (Fin N) → ℝ}
    (hf : f ∈ locals S) : T f ∈ locals S := fun a ha b hb σ => by
  have r := congrFun (h f (swap a b)) σ
  have s : (fun σ => f (σ * swap a b)) = f := funext fun σ => hf a ha b hb σ
  rw [s] at r; exact r.symm

/-- Two routes on colours: first `κ'`, then `κ`, with the colours `z` in between. -/
lemma pair_form (hκ : κ * κ = 1) (S : Finset (Fin N)) (a₀ : C) (x y : S → C) :
    ∑ σ, wearing u S a₀ y σ * pair u κ κ' (wearing u S a₀ x) σ =
      ∑ z, (wearsBoth u S a₀ κ y z : ℝ) * wearsBoth u S a₀ κ' x z / wears u S (paint S a₀ z) -
      wears u S (paint S a₀ y) * wears u S (paint S a₀ x) / N.factorial := by
  have col : ∀ κ x, Coloured u (twoPhases u κ (wearing u S a₀ x)) := fun κ x => mean_coloured _
  have see : ∀ κ x z, ∑ σ, wearing u S a₀ z σ * twoPhases u κ (wearing u S a₀ x) σ = wearsBoth u S a₀ κ x z := by
    intro κ x z
    rw [twoPhases_apply, ← mean_symm, mean_of_coloured (wearing_coloured z), mean_of_coloured (wearing_coloured x)]
    exact sum_wearing_both κ x z
  simp only [pair_apply, mul_sub, sum_sub_distrib]
  rw [← twoPhases_symm hκ, expand_colours (a₀ := a₀) ((twoPhases_alike κ).local (wearing_local y)) (col κ y)
    ((twoPhases_alike κ').local (wearing_local x)) (col κ' x), ← sum_mul]
  simp only [see, sum_wearing, avg, Fintype.card_perm, Fintype.card_fin, mul_div_assoc]

/-- Falling factorials of a table at letter counts, squared. -/
def fits₂ (T : C → C → ℕ) (k : C → C → ℕ) : ℝ := ∏ i, ∏ m, ((T i m).descFactorial (k i m) : ℝ) ^ 2

/-- Weight of the piles `n`. -/
noncomputable def lone (n : C → ℕ) (k : C → ℕ) : ℝ := ∏ i, (((n i).descFactorial (k i) : ℕ) : ℝ)⁻¹

/-- Letter counts of pairs. -/
def counts₂ {X : Type*} [Fintype X] (x y : X → C) (i m : C) : ℕ := counts (fun a => (x a, y a)) (i, m)

/-- One half of the trace: paths `y, z, x`, with the weights of the first and the middle pile. -/
noncomputable def halfTrace (X : Type*) [Fintype X] [DecidableEq X] (n : C → ℕ) (T T' : C → C → ℕ) : ℝ :=
  ∑ y : X → C, ∑ x : X → C, ∑ z : X → C, fits₂ T (counts₂ y z) * fits₂ T' (counts₂ x z) *
    lone n (counts z) ^ 2 * lone n (counts y) ^ 2

omit [Fintype C] in
/-- The statistics of the root see only the piles. -/
lemma root_coloured {B : Module.End ℝ (Perm (Fin N) → ℝ)} (root : ∀ f, B (B f) = pair u κ' κ (pair u κ κ' f)) (a : ℝ)
    (a0 : a ≠ 0) (f : Perm (Fin N) → ℝ) (hf : f ∈ Module.End.eigenspace B a) : Coloured u f := fun π hπ σ => by
  have ev := Module.End.mem_eigenspace_iff.mp hf
  have : f = (a⁻¹ * a⁻¹) • pair u κ' κ (pair u κ κ' f) := by
    rw [← root, ev, map_smul, ev, smul_smul, smul_smul]
    have : a⁻¹ * a⁻¹ * a * a = 1 := by field_simp
    rw [this, one_smul]
  rw [this, Pi.smul_apply, Pi.smul_apply, pair_apply, pair_apply]
  exact congrArg _ (congrArg (· - _) (mean_coloured _ π hπ σ))

theorem pair_trace {B : Module.End ℝ (Perm (Fin N) → ℝ)} (hB : Fair B) (hκ : κ * κ = 1)
    (size : ∀ f, ∑ σ, B f σ ^ 2 = ∑ σ, pair u κ κ' f σ ^ 2) (root : ∀ f, B (B f) = pair u κ' κ (pair u κ κ' f))
    {n : C → ℕ} (hroom : ∀ i, room u i = n i) {T T' : C → C → ℕ}
    (hT : ∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) (hT' : ∀ i j, room (fun x => (u (κ' x), u x)) (i, j) = T' i j)
    {mid : C → C → C} (grid : ∀ i j m, T i m ≠ 0 → T' j m ≠ 0 → m = mid i j) (a₀ : C) (S : Finset (Fin N)) :
    TraceLe B S ((halfTrace S n T T' + halfTrace S n T' T) / 2 - 1) := by
  classical
  have range : ∀ κ κ' f, Coloured u (pair u κ κ' f) := fun κ κ' f π hπ σ => by
    rw [pair_apply, pair_apply]; congr 1; exact mean_coloured _ π hπ σ
  refine trace_by hB size pair_alike pair_const (range κ κ') (root_coloured root) S a₀ (pair_form hκ S a₀) ?_
  set G : ℝ := (((N - #S).factorial : ℕ) : ℝ) with hG
  have F0 : G ≠ 0 := by rw [hG]; positivity
  have both : ∀ {κ : Perm (Fin N)} {T : C → C → ℕ}, (∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) → ∀ x y : S → C,
      (wearsBoth u S a₀ κ x y : ℝ) = G * ∏ i, ∏ m, ((T i m).descFactorial (counts₂ x y i m) : ℝ) := by
    intro κ T hT x y
    have : wearsBoth u S a₀ κ x y = wears (fun x => (u (κ x), u x)) S (paint S (a₀, a₀) fun c => (x c, y c)) := by
      refine congrArg Finset.card (filter_congr fun σ _ => ?_)
      simp only [Wears, ← forall₂_and]
      refine forall₂_congr fun c hc => ?_
      simp only [paint, hc, dite_eq_left, Perm.mul_apply, Prod.ext_iff]
    rw [this, wears_paint_count, Fintype.prod_prod_type]
    simp only [hT]; rfl
  have single : ∀ x : S → C, (wears u S (paint S a₀ x) : ℝ)⁻¹ = G⁻¹ * lone n (counts x) := fun x => by
    rw [wears_paint_count, mul_inv, lone, prod_inv_distrib]; simp only [hroom]; rfl
  have sq2 : ∀ (T : C → C → ℕ) k, (∏ i, ∏ m, ((T i m).descFactorial (k i m) : ℝ)) ^ 2 = fits₂ T k := fun T k => by
    simp only [fits₂, ← prod_pow]
  -- only one colouring in between
  have only : ∀ x y z : S → C, (wearsBoth u S a₀ κ y z : ℝ) * wearsBoth u S a₀ κ' x z ≠ 0 → z = fun c => mid (y c) (x c) := by
    intro x y z ne
    funext c
    have nz : ∀ {T : C → C → ℕ} {κ x}, (∀ i j, room (fun x => (u (κ x), u x)) (i, j) = T i j) →
        (wearsBoth u S a₀ κ x z : ℝ) ≠ 0 → T (x c) (z c) ≠ 0 := by
      intro T κ x hT ne z0
      apply ne
      rw [both hT]
      refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (x c)) (prod_eq_zero (mem_univ (z c)) ?_))
      have : 0 < counts₂ x z (x c) (z c) := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      rw [z0, Nat.descFactorial_eq_zero_iff_lt.mpr this, Nat.cast_zero]
    exact grid _ _ _ (nz hT (left_ne_zero_of_mul ne)) (nz hT' (right_ne_zero_of_mul ne))
  have each : ∀ x y : S → C, (∑ z, (wearsBoth u S a₀ κ y z : ℝ) * wearsBoth u S a₀ κ' x z / wears u S (paint S a₀ z)) ^ 2 /
      (wears u S (paint S a₀ x) * wears u S (paint S a₀ y)) =
      ∑ z, fits₂ T (counts₂ y z) * fits₂ T' (counts₂ x z) * lone n (counts z) ^ 2 * (lone n (counts x) * lone n (counts y)) := by
    intro x y
    have one : ∀ g : (S → C) → ℝ, (∀ z, g z ≠ 0 → z = fun c => mid (y c) (x c)) → (∑ z, g z) ^ 2 = ∑ z, g z ^ 2 := by
      intro g hg
      rw [sum_eq_single (fun c => mid (y c) (x c)) (fun z _ h => by_contra fun ne => h (hg z ne)) (by simp),
        sum_eq_single (fun c => mid (y c) (x c)) (fun z _ h => by
          have : g z = 0 := by_contra fun ne => h (hg z ne)
          rw [this]; simp) (by simp)]
    rw [one _ fun z ne => only x y z fun e => ne (by rw [e, zero_div]), sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [both hT, both hT', div_eq_mul_inv, div_eq_mul_inv, mul_inv, single, single, single, ← sq2, ← sq2]
    field_simp
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => each x y]
  have half : ∀ a b : ℝ, a * b ≤ (b ^ 2 + a ^ 2) / 2 := fun a b => by nlinarith [sq_nonneg (a - b)]
  have pos : ∀ T k, 0 ≤ fits₂ (C := C) T k := fun T k => prod_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  calc _ ≤ ∑ x : S → C, ∑ y : S → C, ∑ z : S → C, (fits₂ T (counts₂ y z) * fits₂ T' (counts₂ x z) * lone n (counts z) ^ 2 * lone n (counts y) ^ 2
          + fits₂ T' (counts₂ x z) * fits₂ T (counts₂ y z) * lone n (counts z) ^ 2 * lone n (counts x) ^ 2) / 2 := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => ?_
        refine (mul_le_mul_of_nonneg_left (half _ _) (mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (sq_nonneg _))).trans (le_of_eq (by ring))
    _ = _ := by
        simp only [← sum_div, sum_add_distrib]
        rw [sum_comm]; rfl

/-! ### The polynomial -/

/-- `cell`, with a factor `a` for every card. -/
noncomputable def cellAt (t a : ℕ) : ℕ[X] := ∑ k ∈ range (t + 1), Polynomial.C (t.choose k ^ 2 * k.factorial * a ^ k) * X ^ k

lemma cellAt_coeff (t a k : ℕ) : t.descFactorial k ^ 2 * a ^ k = k.factorial * (cellAt t a).coeff k := by
  simp only [cellAt, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma cellAt_one (t : ℕ) : cellAt t 1 = cell t := by simp [cellAt, cell]

/-- A middle pile of `s` cards, from the polynomials of the cards that come and those that go. -/
noncomputable def midPoly (s : ℕ) (P Q : ℕ[X]) : ℕ[X] :=
  ∑ r ∈ range (s + 1), Polynomial.C ((s - r).factorial ^ 2 * (r.factorial * P.coeff r * Q.coeff r)) * X ^ r

/-- One route's share of a middle pile. -/
lemma gen_cells (t a : C → ℕ) :
    Gen (univ : Finset C) (fun k => ∏ i, (t i).descFactorial (k i) ^ 2 * a i ^ k i) (∏ i, cellAt (t i) (a i)) := by
  have := gen_prod (univ : Finset C) (A := fun i => {i}) (W := fun i k => (t i).descFactorial (k i) ^ 2 * a i ^ k i)
    (P := fun i => cellAt (t i) (a i)) (fun i _ j _ h => by simpa using h)
    (fun i _ => gen_one i (c := fun m => (t i).descFactorial m ^ 2 * a i ^ m) (cellAt_coeff _ _))
    (fun i _ b hb k => by rw [more_ne (Ne.symm (by simpa using hb))])
  convert this using 1
  ext x; simp

/-- Paths through the middle pile `m`. -/
def through (m : C) : Finset (C × C × C) := univ.map ⟨Prod.mk m, Prod.mk_right_injective m⟩

omit [DecidableEq C] in
lemma mem_through {m : C} {a : C × C × C} : a ∈ through m ↔ a.1 = m := by
  simp only [through, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨x, h⟩ => h ▸ rfl, fun h => ⟨a.2, by rw [← h]⟩⟩

/-- The two ends of the paths through one pile are free. -/
lemma total_ends (m : C) (U V : (C → ℕ) → ℕ) (r : ℕ) :
    total (through m) (fun k => U (fun i => ∑ j, k (m, i, j)) * V fun j => ∑ i, k (m, i, j)) r = total univ U r * total univ V r := by
  induction r generalizing U V with
  | zero => simp only [total, Pi.zero_apply, sum_const_zero]; rfl
  | succ r ih =>
    rw [total, total, total, through, sum_map, sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_congr rfl fun e _ => ?_
    rw [← ih (fun k => U (more e.1 k)) fun k => V (more e.2 k)]
    obtain ⟨e1, e2⟩ := e
    congr 1; funext k
    have one : ∀ i : C, (∑ j' : C, if ((m, i, j') : C × C × C) = (m, e1, e2) then 1 else 0) = if i = e1 then 1 else 0 := fun i => by
      by_cases h : i = e1 <;> simp [h]
    have two : ∀ j : C, (∑ i' : C, if ((m, i', j) : C × C × C) = (m, e1, e2) then 1 else 0) = if j = e2 then 1 else 0 := fun j => by
      by_cases h : j = e2 <;> simp [h]
    refine congrArg₂ (· * ·) (congrArg U (funext fun i => ?_)) (congrArg V (funext fun j => ?_))
    · simp only [more, sum_add_distrib, Function.Embedding.coeFn_mk]; rw [one i]
    · simp only [more, sum_add_distrib, Function.Embedding.coeFn_mk]; rw [two j]

/-- Letter counts of a part of the letters. -/
lemma counts_part {X A B : Type*} [Fintype X] [Fintype A] [DecidableEq A] [DecidableEq B] (w : X → A) (f : A → B) (b : B) :
    counts (fun x => f (w x)) b = ∑ a ∈ univ.filter (fun a => f a = b), counts w a := by
  simp only [counts]
  rw [card_eq_sum_card_fiberwise (f := w) (t := univ.filter fun a => f a = b) fun x hx => by simpa using hx]
  refine sum_congr rfl fun a ha => ?_
  congr 1; ext x; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ (mem_filter.mp ha).2, h⟩⟩

lemma sum_counts {X : Type*} [Fintype X] (y : X → C) : ∑ i, counts y i = Fintype.card X := by
  simp only [counts]
  rw [← card_eq_sum_card_fiberwise (f := y) (t := univ) fun _ _ => mem_coe.mpr (mem_univ _), card_univ]

/-- Weight of the paths `k` through the middle pile `m`. -/
def midWeight (n : C → ℕ) (T T' : C → C → ℕ) (a : C → ℕ) (m : C) (k : C × C × C → ℕ) : ℕ :=
  (n m - ∑ e ∈ through m, k e).factorial ^ 2 *
    ((∏ i, (T i m).descFactorial (∑ j, k (m, i, j)) ^ 2 * a i ^ ∑ j, k (m, i, j)) *
      ∏ j, (T' j m).descFactorial (∑ i, k (m, i, j)) ^ 2)

/-- The paths through all middle piles, as a polynomial. -/
noncomputable def paths (n : C → ℕ) (T T' : C → C → ℕ) (a : C → ℕ) : ℕ[X] :=
  ∏ m, midPoly (n m) (∏ i, cellAt (T i m) (a i)) (∏ j, cell (T' j m))

lemma gen_paths {n : C → ℕ} {T : C → C → ℕ} (col : ∀ m, ∑ i, T i m = n m) (T' : C → C → ℕ) (a : C → ℕ) :
    Gen univ (fun k => ∏ m, midWeight n T T' a m k) (paths n T T' a) := by
  have := gen_prod (univ : Finset C) (A := through) (W := midWeight n T T' a)
    (P := fun m => midPoly (n m) (∏ i, cellAt (T i m) (a i)) (∏ j, cell (T' j m)))
    (fun m _ m' _ h => by
      rw [disjoint_left]; intro x hx hy
      exact h ((mem_through.mp hx).symm.trans (mem_through.mp hy)))
    (fun m _ r => by
      unfold midWeight
      rw [total_length _ fun r => (n m - r).factorial ^ 2]
      rw [total_ends m (fun k => ∏ i, (T i m).descFactorial (k i) ^ 2 * a i ^ k i) fun k => ∏ j, (T' j m).descFactorial (k j) ^ 2]
      have g := gen_cells (fun j => T' j m) (fun _ => 1) r
      simp only [one_pow, mul_one, cellAt_one] at g
      rw [gen_cells (fun i => T i m) a r, g]
      simp only [midPoly, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
      split_ifs with h
      · ring
      · rw [coeff_eq_zero_of_natDegree_lt (p := ∏ i, cellAt (T i m) (a i))]
        · simp
        · refine lt_of_le_of_lt (natDegree_prod_le _ _) ?_
          have : ∀ i, (cellAt (T i m) (a i)).natDegree ≤ T i m := fun i =>
            natDegree_sum_le_of_forall_le _ _ fun _ hk => (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))
          have := sum_le_sum fun i (_ : i ∈ (univ : Finset C)) => this i
          have := col m
          omega)
    (fun m _ b hb k => by
      have ne : ∀ i j, (m, i, j) ≠ b := fun i j e => hb (mem_through.mpr (by rw [← e]))
      have ne' : ∀ e ∈ through m, e ≠ b := fun e he h => hb (h ▸ he)
      simp only [midWeight, more_ne (ne _ _)]
      rw [sum_congr rfl fun e he => more_ne (ne' e he) k])
  have all : (univ : Finset C).biUnion through = univ := by ext x; simp [mem_through]
  rwa [all] at this

/-- **One half of the trace is at most a coefficient.**  Weights `1 / (n i)_r ^ 2` of the first piles are at most
`∑ c a ^ r / (E D ^ r)`. -/
theorem side_le_coeff {X L : Type*} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L] {n : C → ℕ} {T : C → C → ℕ} (T' : C → C → ℕ)
    (col : ∀ m, ∑ i, T i m = n m) {c a : L → ℕ} {E D : ℕ} (E0 : 0 < E) (D0 : 0 < D)
    (row : ∀ i, ∀ r ≤ n i, E * D ^ r * (n i - r).factorial ^ 2 ≤ (∑ l, c l * a l ^ r) * (n i).factorial ^ 2) :
    halfTrace X n T T' ≤ ((Fintype.card X).factorial *
      (∑ l : C → L, Polynomial.C (∏ i, c (l i)) * paths n T T' fun i => a (l i)).coeff (Fintype.card X) : ℕ) /
        (E ^ Fintype.card C * D ^ Fintype.card X * ∏ m, (n m).factorial ^ 2 : ℕ) := by
  classical
  have fact : ∀ i, (0 : ℝ) < (n i).factorial := fun i => by positivity
  have E0' : (0 : ℝ) < E := by exact_mod_cast E0
  have D0' : (0 : ℝ) < D := by exact_mod_cast D0
  have loneM : ∀ k : C → ℕ, lone n k ^ 2 ≤ ∏ m, ((n m - k m).factorial : ℝ) ^ 2 / (n m).factorial ^ 2 := fun k => by
    rw [lone, ← prod_pow]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun m _ => ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_desc_le _ _) 2
  have loneR : ∀ k : C → ℕ, lone n k ^ 2 ≤ ∏ i, (∑ l, (c l : ℝ) * a l ^ k i) / (E * D ^ k i) := fun k => by
    rw [lone, ← prod_pow]
    refine prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => ?_
    by_cases h : k i ≤ n i
    · refine (pow_le_pow_left₀ (by positivity) (inv_desc_le _ _) 2).trans ?_
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have := (Nat.cast_le (α := ℝ)).mpr (row i _ h)
      push_cast at this; linarith
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp; positivity
  set J := Fintype.card X
  -- the paths of all cards, for fixed exponentials
  let w : (C → L) → (X → C) → (X → C) → (X → C) → ℕ := fun l y x z =>
    ∏ m, midWeight n T T' (fun i => a (l i)) m (counts fun b => (z b, y b, x b))
  have count : ∀ l : C → L, ∑ y, ∑ x, ∑ z, w l y x z = J.factorial * (paths n T T' fun i => a (l i)).coeff J := by
    intro l
    rw [← gen_paths col T' (fun i => a (l i)) J, total_eq]
    let e : (X → C × C × C) ≃ (X → C) × (X → C) × (X → C) :=
      (Equiv.arrowProdEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow _ _ _))
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type_right]
    rw [Fintype.sum_prod_type]
    rfl
  have expand : ∀ (y x z : X → C) (l : C → L), (w l y x z : ℝ) = (∏ m, ((n m - counts z m).factorial : ℝ) ^ 2) *
      (fits₂ T (counts₂ y z) * ∏ i, (a (l i) : ℝ) ^ counts y i) * fits₂ T' (counts₂ x z) := by
    intro y x z l
    let k := counts fun b => (z b, y b, x b)
    have kz : ∀ m, ∑ e ∈ through m, k e = counts z m := fun m => by
      rw [show counts z m = _ from counts_part (fun b => (z b, y b, x b)) Prod.fst m]
      exact sum_congr (by ext e; simp [mem_through]) fun _ _ => rfl
    have ky : ∀ m i, ∑ j, k (m, i, j) = counts₂ y z i m := fun m i => by
      rw [show counts₂ y z i m = _ from counts_part (fun b => (z b, y b, x b)) (fun e => (e.2.1, e.1)) (i, m)]
      refine sum_bij (fun j _ => (m, i, j)) (by simp) (by simp) (fun e he => ?_) fun _ _ => rfl
      obtain ⟨e1, e2, e3⟩ := e; simp at he; exact ⟨e3, mem_univ _, by rw [he.1, he.2]⟩
    have kx : ∀ m j, ∑ i, k (m, i, j) = counts₂ x z j m := fun m j => by
      rw [show counts₂ x z j m = _ from counts_part (fun b => (z b, y b, x b)) (fun e => (e.2.2, e.1)) (j, m)]
      refine sum_bij (fun i _ => (m, i, j)) (by simp) (by simp) (fun e he => ?_) fun _ _ => rfl
      obtain ⟨e1, e2, e3⟩ := e; simp at he; exact ⟨e2, mem_univ _, by rw [he.1, he.2]⟩
    have yy : ∀ i, counts y i = ∑ m, counts₂ y z i m := fun i => by
      rw [show counts y i = _ from counts_part (fun b => (y b, z b)) Prod.fst i]
      refine (sum_bij (fun m _ => (i, m)) (by simp) (by simp) (fun e he => ?_) fun _ _ => rfl).symm
      obtain ⟨e1, e2⟩ := e; simp at he; exact ⟨e2, mem_univ _, by rw [he]⟩
    simp only [w, midWeight, k, kz, ky, kx] at *
    push_cast
    simp only [prod_mul_distrib, fits₂]
    rw [prod_comm (f := fun i m => ((T i m).descFactorial (counts₂ y z i m) : ℝ) ^ 2),
      prod_comm (f := fun j m => ((T' j m).descFactorial (counts₂ x z j m) : ℝ) ^ 2)]
    have : ∏ m, ∏ i, (a (l i) : ℝ) ^ counts₂ y z i m = ∏ i, (a (l i) : ℝ) ^ counts y i := by
      rw [prod_comm]; exact prod_congr rfl fun i _ => by rw [prod_pow_eq_pow_sum, yy]
    rw [this]; ring
  have pos : ∀ T k, 0 ≤ fits₂ (C := C) T k := fun T k => prod_nonneg fun _ _ => prod_nonneg fun _ _ => sq_nonneg _
  set Q : ℝ := E ^ Fintype.card C * D ^ J * ∏ m, ((n m).factorial : ℝ) ^ 2
  have each : ∀ y x z : X → C, fits₂ T (counts₂ y z) * fits₂ T' (counts₂ x z) * lone n (counts z) ^ 2 * lone n (counts y) ^ 2 ≤
      (∑ l : C → L, (∏ i, (c (l i) : ℝ)) * w l y x z) / Q := by
    intro y x z
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (loneM _) (mul_nonneg (pos _ _) (pos _ _))) (loneR _) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (pos _ _) (pos _ _)) (prod_nonneg fun _ _ => by positivity))).trans (le_of_eq ?_)
    have DJ : ∏ i, (E * (D : ℝ) ^ counts y i) = E ^ Fintype.card C * D ^ J := by
      rw [prod_mul_distrib, prod_const, card_univ, prod_pow_eq_pow_sum, sum_counts]
    rw [prod_div_distrib, prod_div_distrib, DJ, Fintype.prod_sum]
    simp only [expand, prod_mul_distrib, Q]
    rw [← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_div, mul_comm (∏ m, ((n m).factorial : ℝ) ^ 2)]
    refine congrArg (· / _) ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  refine (sum_le_sum fun y _ => sum_le_sum fun x _ => sum_le_sum fun z _ => each y x z).trans (le_of_eq ?_)
  simp only [← sum_div]
  congr 1
  · rw [sum_congr rfl fun y _ => sum_congr rfl fun x _ => sum_comm, sum_congr rfl fun y _ => sum_comm, sum_comm]
    simp only [← mul_sum]
    rw [finsetSum_coeff, mul_sum]
    push_cast
    refine sum_congr rfl fun l _ => ?_
    have := congrArg (Nat.cast (R := ℝ)) (count l)
    push_cast at this
    rw [this, coeff_C_mul]; push_cast; ring
  · simp only [Q]; push_cast; rfl

end Shufflemath.HumanTime
