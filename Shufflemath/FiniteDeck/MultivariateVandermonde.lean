module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath.FiniteDeck

/-!
# The finite-`c` multivariate Vandermonde identity

Summing, over every allocation of `m` cards across `c` categories with per-category
capacity bounds `r j`, the product of the per-category binomials, recovers the
single-factor binomial of the total capacity:

```
∑ X with ∑ j, X j.val = m, ∏ j, (r j).choose (X j).val = (∑ j, r j).choose m
```

This is the `Fin c`-indexed form of the list-form multivariate Vandermonde
`histAllocSum_choose` (`Shufflemath.FiniteDeck.MultiPileExchange`), stated for
the finite-category fiber space (`Fin c → Fin (M + 1)` with total sum `m`).

**Proof.** Induction on `c`. The zero case is direct (the fiber over `0` is a
single element; the fiber over `m > 0` is empty). The succ case decomposes the
fiber over `(c + 1)` categories by the head value `a = X 0`: the tail is an
`m - a`-allocation of the remaining `c` categories, summed against `(r 0).choose a`.
The tail sum is the induction hypothesis `(∑ i, r (Fin.succ i)).choose (m - a)`
(the tail's own universal form), giving `choose (r 0) a · choose (Σ tail) (m - a)`;
summing over `a` (`a ≤ m`) and applying the two-way `Nat.add_choose_eq` yields
`choose (r 0 + Σ tail) m = choose (Σ r) m`.
-/

/-- **Finite-`c` multivariate Vandermonde.** The sum, over every allocation of
`m` cards across `c` categories with capacity bounds `r j`, of the product of the
per-category binomials, equals the binomial of the total capacity. -/
theorem multivariate_vandermonde (c : ℕ) : ∀ M (r : Fin c → ℕ) (m : ℕ) (_hm : m ≤ M),
    ∑ X ∈ (Finset.univ : Finset (Fin c → Fin (M + 1))).filter
        (fun X => (∑ j, (X j).val) = m),
        ∏ j, Nat.choose (r j) (X j).val = Nat.choose (∑ j, r j) m := by
  induction c with
  | zero =>
    intro M r m _hm
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hn : ¬(0 = m) := by intro h; exact hm0 h.symm
      have hpos : 0 < m := by omega
      simp [hn, Nat.choose_eq_zero_of_lt hpos]
  | succ cc ih =>
    intro M r m _hm
    -- STEP 1: the fiberwise decomposition over the head value
    have decomp : (∑ X ∈ (Finset.univ : Finset (Fin (cc + 1) → Fin (M + 1))).filter
        (fun X => (∑ j, (X j).val) = m),
        ∏ j, Nat.choose (r j) (X j).val) =
      ∑ a : Fin (M + 1), ∑ rest : Fin cc → Fin (M + 1),
        (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
          Nat.choose (r 0) (a.val) * ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
        else 0) := by
      rw [Finset.sum_filter]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (cc + 1) => Fin (M + 1)))]
      rw [Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Fin.prod_univ_succ]
    rw [decomp]
    -- STEP 2: the per-head-value inner sum (the tail allocation)
    have inner : ∀ a : Fin (M + 1),
        (∑ rest : Fin cc → Fin (M + 1),
          (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
            Nat.choose (r 0) (a.val) * ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
          else 0)) =
        Nat.choose (r 0) (a.val) *
          (if a.val ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - a.val) else 0) := by
      intro a
      by_cases h1 : a.val ≤ m
      · -- factor the head choose out of the ite (per-rest)
        have hfact2 : (∑ rest : Fin cc → Fin (M + 1),
            (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
              Nat.choose (r 0) (a.val) * ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
            else 0)) =
          ∑ rest : Fin cc → Fin (M + 1),
            Nat.choose (r 0) (a.val) * (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
              ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
            else 0) := by
          apply Finset.sum_congr rfl
          intro rest hrest
          by_cases hcond : a.val + (∑ i : Fin cc, (rest i).val) = m
          · simp [hcond]
          · simp [hcond]
        rw [hfact2, ← Finset.mul_sum]
        -- the factored ite-sum is a filtered sum over the tail
        rw [← Finset.sum_filter]
        -- the predicate: a.val + Σ rest = m ⟺ Σ rest = m - a.val
        rw [show (Finset.filter (fun rest : Fin cc → Fin (M + 1) => a.val + (∑ i : Fin cc, (rest i).val) = m)
            (Finset.univ : Finset (Fin cc → Fin (M + 1)))) =
            (Finset.filter (fun rest : Fin cc → Fin (M + 1) => (∑ i : Fin cc, (rest i).val) = m - a.val)
            (Finset.univ : Finset (Fin cc → Fin (M + 1)))) from
          Finset.filter_congr (fun rest _ => by omega)]
        -- the induction hypothesis on the tail
        rw [ih (M) (fun i => r (Fin.succ i)) (m - a.val) (by omega)]
        rw [ite_eq_left h1]
      · -- a.val > m: the ite never fires
        have hfalse : ∀ rest : Fin cc → Fin (M + 1), ¬(a.val + (∑ i : Fin cc, (rest i).val) = m) := by
          intro rest hcond
          have h1a : a.val > m := not_le.mp h1
          have h2 : (∑ i : Fin cc, (rest i).val) ≥ 0 := by simp
          omega
        have hsum : (∑ rest : Fin cc → Fin (M + 1),
            (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
              Nat.choose (r 0) (a.val) * ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
            else 0)) = 0 := by
          simp only [hfalse, ite_false]
          simp
        rw [hsum]
        rw [ite_eq_right h1] at *
        simp
    -- STEP 3: rewrite the outer sum with the per-head-value identity
    rw [show (∑ a : Fin (M + 1), ∑ rest : Fin cc → Fin (M + 1),
        (if (a.val + (∑ i : Fin cc, (rest i).val) = m) then
          Nat.choose (r 0) (a.val) * ∏ i : Fin cc, Nat.choose (r i.succ) (rest i).val
        else 0)) =
      ∑ a : Fin (M + 1), Nat.choose (r 0) (a.val) *
        (if a.val ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - a.val) else 0) from
      Finset.sum_congr rfl (fun a _ => inner a)]
    -- STEP 4: the range form (sum over a ∈ range (m + 1))
    have h_outer : (∑ a : Fin (M + 1), Nat.choose (r 0) (a.val) *
        (if a.val ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - a.val) else 0)) =
      ∑ i ∈ Finset.range (m + 1), Nat.choose (r 0) i * (if i ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - i) else 0) := by
      rw [Finset.sum_fin_eq_sum_range]
      have h_dite : (∑ i ∈ Finset.range (M + 1), (if h : i < M + 1 then Nat.choose (r 0) ((⟨i, h⟩ : Fin (M + 1)).val) * (if (⟨i, h⟩ : Fin (M + 1)).val ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - (⟨i, h⟩ : Fin (M + 1)).val) else 0) else 0)) =
          ∑ i ∈ Finset.range (M + 1), Nat.choose (r 0) i * (if i ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - i) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [dite_eq_left hi]
      rw [h_dite]
      symm
      apply Finset.sum_subset (by intro i hi; have hi' := Finset.mem_range.mp hi; exact Finset.mem_range.mpr (by omega))
      intro i hi hi_not
      have h2 : ¬(i ≤ m) := by
        intro h3
        exact hi_not (Finset.mem_range.mpr (by omega))
      simp [h2]
    rw [h_outer]
    have h_ite : (∑ i ∈ Finset.range (m + 1), Nat.choose (r 0) i * (if i ≤ m then Nat.choose (∑ i : Fin cc, r i.succ) (m - i) else 0)) =
        ∑ i ∈ Finset.range (m + 1), Nat.choose (r 0) i * Nat.choose (∑ i : Fin cc, r i.succ) (m - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : i ≤ m := by
        have := Finset.mem_range.mp hi
        omega
      rw [ite_eq_left h]
    rw [h_ite]
    -- STEP 5: the two-way Vandermonde
    have H : ∑ i ∈ Finset.range (m + 1), Nat.choose (r 0) i * Nat.choose (∑ i : Fin cc, r i.succ) (m - i) =
        Nat.choose (r 0 + ∑ i : Fin cc, r i.succ) m := by
      have key := Nat.add_choose_eq (r 0) (∑ i : Fin cc, r i.succ) m
      rw [Finset.Nat.antidiagonal_eq_image] at key
      have inj : Set.InjOn (fun i : ℕ => (i, m - i)) ((Finset.range (m + 1)) : Set ℕ) := by
        intro i _ j _ hij
        exact (Prod.mk.inj hij).1
      rw [Finset.sum_image inj] at key
      exact key.symm
    rw [Fin.sum_univ_succ]
    exact H

/-- **The per-pile numerator total (finite-`c` lumped kernels).** Summing the
product of per-category binomials over every allocation of `k` cards across the
categories with capacities `X j` — with the components bounded by the total
capacity `ΣX` — recovers the universal per-pile denominator `choose (ΣX) k`.
This is the direct `Fin c → ℕ`/`Fin c → Fin (ΣX+1)`-indexed form of the
per-pile T5 denominator — the Fin-c counterpart of the list-form
`histAllocSum_choose`, used for the Fin-c-indexed lumped kernels. -/
theorem fin_lumpedNum_sum (c : ℕ) (X : Fin c → ℕ) (k : ℕ) (hX : k ≤ Finset.univ.sum X) :
    ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (Finset.univ.sum X + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ∏ j, Nat.choose (X j) (a j).val = Nat.choose (Finset.univ.sum X) k :=
  multivariate_vandermonde c (Finset.univ.sum X) X k hX


/-! ## The general-`c` π-mass identity (the π-normalization leg of the general-`c`
πK = π tail)

Over the finite-category state space `Fin c → Fin (m + 1)` (every allocation of
`m` cards), the per-category weight `∏_j choose (r_j) (X_j)` summed over the
valid (per-category-bounded) carrier equals `choose (Σ r) m` — the bounds are
redundant via the vanishing trick (a term with a violated bound has a zero
`choose` factor).  This is the general-`c` form of the two-pile
`validHistPi_mass`, proved from the landed `multivariate_vandermonde`. -/

/-- The general-`c` valid histogram state space: the `c`-category allocations of
`m` cards with per-category bounds `r j` — the `Fin c → Fin (m + 1)` carrier with
total sum `m` (values are automatically bounded by `m`) and per-category bounds
`X j ≤ r j`.  The bounds are redundant for the π-mass sum (the vanishing trick,
below) — a distinct `def` keeps the carrier honest. -/
def validHistSetC (c : ℕ) (m : ℕ) (r : Fin c → ℕ) : Finset (Fin c → Fin (m + 1)) :=
  (Finset.univ : Finset (Fin c → Fin (m + 1))).filter
    (fun X => (∑ j, (X j).val) = m ∧ (∀ j, (X j).val ≤ r j))

/-- The general-`c` histogram π law: the per-category weight `∏_j choose (r_j) (X_j)`
normalized by the universal denominator `choose (Σ r) m` (total deck size `N = Σ r`). -/
noncomputable def validHistPiC (c : ℕ) (m : ℕ) (r : Fin c → ℕ) (X : Fin c → Fin (m + 1)) : Rat :=
  ((∏ j, Nat.choose (r j) (X j).val : Nat) : Rat) / (Nat.choose (∑ j, r j) m : Rat)

/-- **The general-`c` π-mass identity**: the general-`c` histogram π law is a
probability distribution over the valid allocation carrier — its sum is `1`, the
`Fin c`-indexed analogue of the two-pile `validHistPi_mass`.  The bounds are
redundant via the vanishing trick (a bound-violating term has a zero `choose`
factor), so the sum reduces to the `multivariate_vandermonde` column-total over
the pure Σ = `m` carrier. -/
theorem validHistPiC_mass (c m : ℕ) (r : Fin c → ℕ) (hm : m ≤ ∑ j, r j) :
    ∑ X ∈ validHistSetC c m r, validHistPiC c m r X = 1 := by
  have hvanish : ∀ X ∈ (Finset.univ : Finset (Fin c → Fin (m + 1))).filter
        (fun X => (∑ j, (X j).val) = m),
      ¬ (∀ j, (X j).val ≤ r j) → (∏ j, Nat.choose (r j) (X j).val) = 0 := by
    intro X _ hneg
    obtain ⟨j, hj⟩ := not_forall.mp hneg
    have h0 : Nat.choose (r j) (X j).val = 0 := Nat.choose_eq_zero_of_lt (not_le.mp hj)
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  have hsubset : validHistSetC c m r ⊆
      (Finset.univ : Finset (Fin c → Fin (m + 1))).filter
        (fun X => (∑ j, (X j).val) = m) := by
    intro X hX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, (Finset.mem_filter.mp hX).2.1⟩
  have hsum_V_pure : ∑ X ∈ validHistSetC c m r, ∏ j, Nat.choose (r j) (X j).val =
      ∑ X ∈ (Finset.univ : Finset (Fin c → Fin (m + 1))).filter
        (fun X => (∑ j, (X j).val) = m), ∏ j, Nat.choose (r j) (X j).val := by
    apply Finset.sum_subset hsubset
    intro X hX hX_not
    have hnot : ¬ (∀ j, (X j).val ≤ r j) := by
      intro hb
      have hmem : X ∈ validHistSetC c m r :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ X, ⟨Finset.mem_filter.mp hX |>.2, hb⟩⟩
      exact hX_not hmem
    exact hvanish X hX hnot
  have hcast : (∑ X ∈ validHistSetC c m r, validHistPiC c m r X) =
      ((∑ X ∈ validHistSetC c m r, ∏ j, Nat.choose (r j) (X j).val : Nat) : Rat) /
        (Nat.choose (∑ j, r j) m : Rat) := by
    simp only [validHistPiC]
    rw [← Finset.sum_div, ← Nat.cast_sum]
  rw [hcast, hsum_V_pure, multivariate_vandermonde c m r m (le_refl m)]
  have hpos : (Nat.choose (∑ j, r j) m : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos hm))
  exact div_self hpos


/-! ## The general-`c` histogram-level kernel

The general-`c` histogram-level exchange kernel — the Fin-c analogue of the
two-pile `histogramTransition` in `HistogramFiber.lean`: for a valid `X` (Σ = `m`,
bounds `r j`), the transition mass `X → X'` via a `k`-swap, summed over every
per-category removed/added pair `(a, b)` with total `k` — each `(a, b)` contributing
the two-pile-exchange numerator `∏ j, choose (X j) (a j) * choose (r j - X j) (b j)`,
normalized by the universal denominator `choose m k * choose (Σ r - m) k`. -/

/-- The general-`c` histogram-level exchange kernel: the `Σ` over per-category
removed/added pairs `(a, b)` with total `k` of the two-pile-exchange numerator
(the two-pile `histogramTransition` summed over the preimages, in the Fin-c
spelling).  -/
noncomputable def histogramTransitionC (c : ℕ) (m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (X X' : Fin c → Fin (m + 1)) : Rat :=
  ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun a => (∑ j, (a j).val) = k),
  ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun b => (∑ j, (b j).val) = k),
    if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
    then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
          ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
    else 0

end Shufflemath.FiniteDeck
