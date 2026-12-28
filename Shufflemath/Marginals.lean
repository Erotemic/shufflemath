module

public import Shufflemath.Observation

@[expose] public section

/-!
# Limits of tests using two separate marginal laws

A table of common mass need not sum to one. Complete it with the product
of the deficits, keeping the original law on rows with forbidden cells.
Any new law on observations can then be lifted without increasing TV.
-/

namespace Shufflemath.Dist

open Finset FiniteDeck

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Realize a desired observation law by reweighting whole fibers.
Only observations possible under the reference law may receive mass. -/
theorem lift_observation (q : Dist α) (f : α → β) (b : Dist β)
    (support : ∀ y, mass (q.map f) y = 0 → mass b y = 0) :
    ∃ p : Dist α, p.map f = b ∧ tv p q = tv b (q.map f) := by
  classical
  let w y := mass b y / mass (q.map f) y
  let r x := w (f x) * mass q x
  have fibre (y : β) : ∑ x ∈ univ.filter (fun x => f x = y), r x = mass b y := by
    calc
      _ = w y * mass (q.map f) y := by
        rw [map_mass_eq_univ_fiber, ← sum_filter, mul_sum]
        exact sum_congr rfl fun x hx => by simp only [r, (mem_filter.mp hx).2]
      _ = _ := by
        by_cases h : mass (q.map f) y = 0
        · rw [h, mul_zero, support y h]
        · exact div_mul_cancel₀ _ h
  have total : ∑ x, r x = 1 := by
    rw [← sum_fiberwise univ f]
    simp only [fibre, sum_mass]
  let p := ofFun r (fun x => mul_nonneg (div_nonneg (mass_nonneg ..) (mass_nonneg ..))
    (mass_nonneg ..)) total
  have hp : p.map f = b := by
    apply dist_ext
    intro y
    rw [map_mass_eq_univ_fiber, ← sum_filter]
    exact fibre y
  exact ⟨p, hp, by rw [← hp, tv_map_eq_of_ratio p q f w (fun _ => rfl)]⟩

/-- Shared mass bounds the distance even when some cells have zero mass. -/
theorem tv_le_of_common (p q : Dist α) (f : α → ℚ)
    (hp : ∀ x, f x ≤ mass p x) (hq : ∀ x, f x ≤ mass q x) :
    tv p q ≤ 1 - ∑ x, f x := by
  have h := sum_le_sum (s := univ) fun x _ =>
    show |mass p x - mass q x| ≤ mass p x + mass q x - 2 * f x from
      abs_le.mpr ⟨by linarith [hp x], by linarith [hq x]⟩
  rw [sum_sub_distrib, sum_add_distrib, sum_mass, sum_mass, ← mul_sum] at h
  unfold tv
  linarith

namespace Table

/-- Row totals of a finite table. -/
def row (r : α × β → ℚ) (i : α) := ∑ j, r (i,j)

/-- Column totals of a finite table. -/
def col (r : α × β → ℚ) (j : β) := ∑ i, r (i,j)

lemma total_row (r : α × β → ℚ) : ∑ i, row r i = ∑ z, r z :=
  (Fintype.sum_prod_type r).symm

lemma total_col (r : α × β → ℚ) : ∑ j, col r j = ∑ z, r z := by
  unfold col
  rw [sum_comm, Fintype.sum_prod_type]

/-- A nonnegative vector is zero everywhere when its total vanishes. -/
private lemma at_zero (v : α → ℚ) (h : ∀ i, 0 ≤ v i) (i : α)
    (e : ∑ j, v j = 0) : v i = 0 :=
  (sum_eq_zero_iff_of_nonneg (fun j _ => h j)).mp e i (mem_univ i)

/-- Fill any rectangular deficit. No positive mass is added to a full row. -/
theorem complete (p : Dist (α × β)) (r : α × β → ℚ)
    (hr : ∀ z, 0 ≤ r z) (ha : ∀ i, row r i ≤ row (mass p) i)
    (hb : ∀ j, col r j ≤ col (mass p) j) :
    ∃ w : Dist (α × β), row (mass w) = row (mass p) ∧ col (mass w) = col (mass p) ∧
      (∀ z, r z ≤ mass w z) ∧
      ∀ i, row r i = row (mass p) i → ∀ j, mass w (i,j) = r (i,j) := by
  let a i := row (mass p) i - row r i
  let b j := col (mass p) j - col r j
  have a0 (i) : 0 ≤ a i := sub_nonneg.mpr (ha i)
  have b0 (j) : 0 ≤ b j := sub_nonneg.mpr (hb j)
  have same : ∑ i, a i = ∑ j, b j := by
    simp only [a, b, sum_sub_distrib, total_row, total_col]
  let g (z : α × β) := r z + a z.1 * b z.2 / ∑ i, a i
  have ge (z) : r z ≤ g z := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (a0 _) (b0 _)) (sum_nonneg fun i _ => a0 i))
  have rows : row g = row (mass p) := by
    funext i
    simp only [row, g, sum_add_distrib, ← sum_div, ← mul_sum, ← same]
    by_cases h : ∑ i, a i = 0
    · rw [h, mul_zero, zero_div, add_zero]
      exact (sub_eq_zero.mp (at_zero _ a0 i h)).symm
    · rw [mul_div_cancel_right₀ _ h]
      exact add_sub_cancel _ _
  have cols : col g = col (mass p) := by
    funext j
    simp only [col, g, sum_add_distrib, ← sum_div, ← sum_mul, mul_comm (∑ i, a i)]
    by_cases h : ∑ i, a i = 0
    · rw [h, mul_zero, zero_div, add_zero]
      exact (sub_eq_zero.mp (at_zero _ b0 j (same.symm.trans h))).symm
    · rw [mul_div_cancel_right₀ _ h]
      exact add_sub_cancel _ _
  have total : ∑ z, g z = 1 := by rw [← total_row, rows, total_row, sum_mass]
  refine ⟨ofFun g (fun z => (hr z).trans (ge z)) total, rows, cols, ge, ?_⟩
  intro i h j
  change g (i,j) = _
  simp [g, a, h]

omit [Fintype β] in
/-- Trim each column to its available capacity by a constant factor. -/
theorem trim (f : α × β → ℚ) (b : β → ℚ)
    (hf : ∀ z, 0 ≤ f z) (hb : ∀ j, 0 ≤ b j) :
    ∃ r : α × β → ℚ, (∀ z, 0 ≤ r z) ∧ (∀ z, r z ≤ f z) ∧
      ∀ j, col r j = min (col f j) (b j) := by
  let k j := if col f j ≤ b j then 1 else b j / col f j
  have bounds (j) : 0 ≤ k j ∧ k j ≤ 1 := by
    unfold k
    split
    · exact ⟨zero_le_one, le_rfl⟩
    next h =>
      have lt := lt_of_not_ge h
      have pos := (hb j).trans_lt lt
      exact ⟨div_nonneg (hb j) pos.le, (div_le_one pos).mpr lt.le⟩
  refine ⟨fun z => k z.2 * f z, fun z => mul_nonneg (bounds _).1 (hf _),
    fun z => mul_le_of_le_one_left (hf _) (bounds _).2, ?_⟩
  intro j
  change ∑ i, k j * f (i,j) = _
  rw [← mul_sum]
  change k j * col f j = _
  unfold k
  split
  next h => rw [one_mul, min_eq_left h]
  next h =>
    have lt := lt_of_not_ge h
    rw [div_mul_cancel₀ _ ((hb j).trans_lt lt).ne', min_eq_right lt.le]

/-- A certificate that no lower bound based only on two marginal laws
can exceed the indicated value. Reserve the mass u on rows with a
forbidden cell. The proposed common mass f may use the entire column
capacities, even though part of each capacity may already be reserved. -/
theorem matching_marginals (p q : Dist (α × β)) (u f : α × β → ℚ)
    (hu : ∀ z, 0 ≤ u z) (up : ∀ z, u z ≤ mass p z)
    (forbidden : ∀ i j, mass q (i,j) = 0 → u (i,j) = 0 ∧ row u i = row (mass p) i)
    (hf : ∀ z, 0 ≤ f z) (fq : ∀ z, f z ≤ mass q z)
    (ha : ∀ i, row u i + row f i ≤ row (mass p) i)
    (hb : ∀ j, col f j ≤ col (mass p) j) :
    ∃ w : Dist (α × β), row (mass w) = row (mass p) ∧ col (mass w) = col (mass p) ∧
      (∀ z, mass q z = 0 → mass w z = 0) ∧
      tv w q ≤ 1 - (∑ z, f z) + ∑ z, u z := by
  obtain ⟨r, hr, rf, cap⟩ := trim f (fun j => col (mass p) j - col u j) hf
    fun j => sub_nonneg.mpr (sum_le_sum fun i _ => up (i,j))
  let g z := u z + r z
  have rg (i) : row g i = row u i + row r i := sum_add_distrib
  have a (i) : row g i ≤ row (mass p) i := by
    rw [rg]
    exact (add_le_add le_rfl (sum_le_sum fun j _ => rf (i,j))).trans (ha i)
  have b (j) : col g j ≤ col (mass p) j := by
    have cg : col g j = col u j + col r j := sum_add_distrib
    rw [cg, cap]
    linarith [min_le_right (col f j) (col (mass p) j - col u j)]
  obtain ⟨w, wa, wb, gw, fixed⟩ := complete p g (fun z => add_nonneg (hu z) (hr z)) a b
  refine ⟨w, wa, wb, ?_, ?_⟩
  · rintro ⟨i,j⟩ h
    obtain ⟨zero, full⟩ := forbidden i j h
    have eq : row g i = row (mass p) i := by
      refine le_antisymm (a i) ?_
      rw [rg, full]
      exact le_add_of_nonneg_right (sum_nonneg fun j _ => hr (i,j))
    have rz := le_antisymm ((rf (i,j)).trans ((fq (i,j)).trans_eq h)) (hr _)
    rw [fixed i eq j]
    exact (congrArg₂ (· + ·) zero rz).trans (zero_add _)
  · have loss : (∑ z, f z) ≤ (∑ z, r z) + ∑ z, u z := by
      rw [← total_col, ← total_col, ← total_col, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rw [cap, ← min_add_add_right, sub_add_cancel]
      exact le_min (le_add_of_nonneg_right (sum_nonneg fun i _ => hu (i,j))) (hb j)
    have shared := tv_le_of_common w q r
      (fun z => (le_add_of_nonneg_left (hu z)).trans (gw z)) (fun z => (rf z).trans (fq z))
    linarith

/-- The dual certificate. Selecting a set of rows and a set of columns
gives an intersection event. Fractional selections work as well. -/
theorem rectangle_bound (p q : Dist (α × β)) (s : α → ℚ) (t : β → ℚ)
    (hs : ∀ i, s i ∈ Set.Icc 0 1) (ht : ∀ j, t j ∈ Set.Icc 0 1) :
    (∑ i, s i * row (mass p) i) + (∑ j, t j * col (mass p) j) - 1 -
      ∑ z, s z.1 * t z.2 * mass q z ≤ tv p q := by
  have point (z : α × β) :
      s z.1 * mass p z + t z.2 * mass p z - mass p z - s z.1 * t z.2 * mass q z ≤
        (mass p z - mass q z + |mass p z - mass q z|) / 2 := by
    obtain ⟨a, b⟩ := hs z.1
    obtain ⟨c, d⟩ := ht z.2
    have l := mul_nonneg (mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d))
      (mass_nonneg p z)
    rcases le_total (mass p z) (mass q z) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [mul_nonneg (mul_nonneg a c) (sub_nonneg.mpr h)]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have st := (mul_le_of_le_one_left c b).trans d
      linarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr h)]
  have bound := sum_le_sum (s := univ) fun z _ => point z
  have first : ∑ z, s z.1 * mass p z = ∑ i, s i * row (mass p) i := by
    rw [Fintype.sum_prod_type]
    simp only [row, mul_sum]
  have second : ∑ z, t z.2 * mass p z = ∑ j, t j * col (mass p) j := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [col, mul_sum]
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_div, first, second, sum_mass] at bound
  unfold tv
  linarith

lemma row_eq (p : Dist (α × β)) : row (mass p) = mass (p.map Prod.fst) := by
  classical
  funext i
  rw [map_mass_eq_univ_fiber, Fintype.sum_prod_type, sum_comm]
  simp [row]

lemma col_eq (p : Dist (α × β)) : col (mass p) = mass (p.map Prod.snd) := by
  classical
  funext j
  rw [map_mass_eq_univ_fiber, Fintype.sum_prod_type]
  simp [col]

end Table

open Table

/-- On the original sample space, match the two marginals separately.
The shared-mass certificate lives entirely on the two observations. -/
theorem match_observations {Ω : Type*} [Fintype Ω] (p q : Dist Ω) (g : Ω → α × β)
    (u f : α × β → ℚ) (hu : ∀ z, 0 ≤ u z) (up : ∀ z, u z ≤ mass (p.map g) z)
    (forbidden : ∀ i j, mass (q.map g) (i,j) = 0 →
      u (i,j) = 0 ∧ row u i = row (mass (p.map g)) i)
    (hf : ∀ z, 0 ≤ f z) (fq : ∀ z, f z ≤ mass (q.map g) z)
    (ha : ∀ i, row u i + row f i ≤ row (mass (p.map g)) i)
    (hb : ∀ j, col f j ≤ col (mass (p.map g)) j) :
    ∃ w : Dist Ω, w.map (Prod.fst ∘ g) = p.map (Prod.fst ∘ g) ∧
      w.map (Prod.snd ∘ g) = p.map (Prod.snd ∘ g) ∧
      tv w q ≤ 1 - (∑ z, f z) + ∑ z, u z := by
  obtain ⟨b, rows, cols, supp, bound⟩ :=
    matching_marginals (p.map g) (q.map g) u f hu up forbidden hf fq ha hb
  obtain ⟨w, hw, dist⟩ := lift_observation q g b supp
  rw [row_eq, row_eq] at rows
  rw [col_eq, col_eq] at cols
  simp only [← hw, Convexity.StdSimplex.map_map] at rows cols
  exact ⟨w, dist_ext (congrFun rows), dist_ext (congrFun cols), dist.trans_le bound⟩

end Shufflemath.Dist
