module

public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic
public import Shufflemath.FiniteDeck.Histograms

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


/-- **Kernel-carrier Vandermonde**: the sum of the per-category binomials over the
`Fin c → Fin (k + 1)` carrier (total `k`) equals the binomial of the total capacity —
the `fin_lumpedNum_sum` statement over the kernel's `Fin (k+1)` carrier shape. -/
theorem fin_lumpedNum_sum_k (c : ℕ) (X : Fin c → ℕ) (k : ℕ) (hX : k ≤ Finset.univ.sum X) :
    ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ∏ j, Nat.choose (X j) (a j).val = Nat.choose (Finset.univ.sum X) k := by
  have key := fin_lumpedNum_sum c X k hX
  let i : (Fin c → Fin (k + 1)) → (Fin c → Fin (Finset.univ.sum X + 1)) := fun a =>
    fun j => ⟨(a j).val, by
      have h1 : (a j).val < k + 1 := Fin.is_lt (a j)
      have h2 : (a j).val ≤ k := by omega
      have h3 : k ≤ Finset.univ.sum X := hX
      omega⟩
  have hle : ∀ (a : Fin c → Fin (k + 1)), (∑ j, (a j).val) = k → ∀ j, (a j).val < Finset.univ.sum X + 1 := by
    intro a ha j
    have h1 : (a j).val ≤ k := by
      have hle' := Finset.single_le_sum (f := fun j' => (a j').val) (fun j' _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have h2 : k ≤ Finset.univ.sum X := hX
    omega
  have hi : ∀ (a : Fin c → Fin (k + 1)) (ha : a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k)), i a ∈
    (Finset.univ : Finset (Fin c → Fin (Finset.univ.sum X + 1))).filter
      (fun c => (∑ j, (c j).val) = k) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsum := (Finset.mem_filter.mp ha).2
    have hvals : (∑ j, ((i a) j).val) = (∑ j, (a j).val) := rfl
    rw [hvals]
    exact hsum
  have inj : ∀ (a₁ : Fin c → Fin (k + 1)) (ha₁ : a₁ ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k)) (a₂ : Fin c → Fin (k + 1)) (ha₂ : a₂ ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k)), i a₁ = i a₂ → a₁ = a₂ := by
    intro a₁ ha₁ a₂ ha₂ heq
    funext j
    have h : ((i a₁) j).val = ((i a₂) j).val := congrArg (fun f => (f j).val) heq
    exact Fin.ext h
  have surj : ∀ b ∈ (Finset.univ : Finset (Fin c → Fin (Finset.univ.sum X + 1))).filter
        (fun c => (∑ j, (c j).val) = k), ∃ a, ∃ (ha : a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k)), i a = b := by
    intro b hb
    have hsum := (Finset.mem_filter.mp hb).2
    have hle : ∀ j, (b j).val ≤ k := by
      intro j
      have hle' := Finset.single_le_sum (f := fun j' => (b j').val) (fun j' _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have b_lt : ∀ j, (b j).val < k + 1 := fun j => by have := hle j; omega
    let a' : Fin c → Fin (k + 1) := fun j => ⟨(b j).val, b_lt j⟩
    refine ⟨a', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hvals : (∑ j, (a' j).val) = (∑ j, (b j).val) := rfl
      rw [hvals]
      exact hsum
    · funext j
      exact Fin.ext (by rfl)
  have hcong : ∀ (a : Fin c → Fin (k + 1)) (ha : a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k)), (∏ j, Nat.choose (X j) (a j).val) = (∏ j, Nat.choose (X j) ((i a) j).val) := by
    intro a ha
    rfl
  have hsum_eq : (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ∏ j, Nat.choose (X j) (a j).val) =
    (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (Finset.univ.sum X + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ∏ j, Nat.choose (X j) (b j).val) := by
    apply Finset.sum_bij (fun a _ => i a) hi inj surj hcong
  rw [hsum_eq]
  exact key

/-- **Per-component bounded-sub total identity**: summing Nat-subtracted
components whose per-category bounds are respected, recovers the subtracted
total. -/
theorem sum_sub_of_le (c : ℕ) (Y a : Fin c → ℕ) (h : ∀ j, a j ≤ Y j) :
    ∑ j, (Y j - a j) = (∑ j, Y j) - (∑ j, a j) := by
  induction c with
  | zero => rfl
  | succ cc ih =>
    have h0 : a 0 ≤ Y 0 := h 0
    have hcc : ∀ j : Fin cc, a j.succ ≤ Y j.succ := fun j => h j.succ
    have ih' := ih (fun j : Fin cc => Y j.succ) (fun j : Fin cc => a j.succ) hcc
    rw [Fin.sum_univ_succ]
    rw [ih']
    have hY : (∑ i : Fin cc, Y i.succ) ≥ (∑ i : Fin cc, a i.succ) :=
      Finset.sum_le_sum (fun i _ => hcc i)
    have hsumY : (∑ j, Y j) = Y 0 + (∑ i : Fin cc, Y i.succ) := Fin.sum_univ_succ Y
    have hsuma : (∑ j, a j) = a 0 + (∑ i : Fin cc, a i.succ) := Fin.sum_univ_succ a
    omega

/-- **Bridge: the general-`c` histogram kernel is the sum of the per-`(a, b)` lumped
    transition kernels.**  The honest general-`c` kernel (`histogramTransitionC`, the
    `Fin c → Fin (m + 1)` Finset-carrier object used for the πK = π stationary law)
    factors, `per (a, b)`, exactly like the two-pile `histogramTransition` bridge into
    the lumped product form: the joint numerator over the whole carrier is the product
    of per-pile lumped numerators, and the universal denominator is the lumped product
    denominator (`choose (ΣX) k * choose (Σ(r − X)) k`).

    This identifies the general-`c` honest kernel with the reusable `lumpedTransition`
    API (`Histograms.lean`, the explicit product form that carries the kernel
    derivations — row-sum, zero/positivity conditions, symmetry, well-definedness),
    in the `Fin c → Fin (k + 1)` sum-over-`(a, b)` spelling the kernel already uses. -/
theorem histogramTransitionC_eq_sum_lumpedTransition (c : ℕ) (m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (X X' : Fin c → Fin (m + 1))
    (hXm : ∑ j, (X j).val = m) (hXle : ∀ j, (X j).val ≤ r j) :
    histogramTransitionC c m r k X X' =
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
        if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
        then lumpedTransition c (fun j => (X j).val) (fun j => r j - (X j).val) k
          (fun j => (a j).val) (fun j => (b j).val)
        else 0 := by
  have hRsum : (Finset.univ : Finset (Fin c)).sum (fun j => r j - (X j).val) =
      (Finset.univ.sum r) - m := by
    rw [sum_sub_of_le c r (fun j => (X j).val) hXle, hXm]
  unfold histogramTransitionC lumpedTransition lumpedNum
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases hcond : (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    rw [Finset.prod_mul_distrib]
    have hXsum : (Finset.univ : Finset (Fin c)).sum (fun j => (X j).val) = m := hXm
    rw [hRsum, hXsum]
    push_cast
    ring
  · rw [ite_eq_right hcond, ite_eq_right hcond]

theorem histogramTransitionC_rowSum (c : ℕ) (m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (_hm : m ≤ ∑ j, r j) (hk1 : k ≤ m) (hk2 : k ≤ (∑ j, r j) - m)
    (X : Fin c → Fin (m + 1)) (hX : X ∈ validHistSetC c m r) :
    ∑ X' ∈ validHistSetC c m r, histogramTransitionC c m r k X X' = 1 := by
  rcases Finset.mem_filter.mp hX with ⟨_, hmem⟩
  have hsum : ∑ j, (X j).val = m := hmem.1
  have hXle : ∀ j, (X j).val ≤ r j := hmem.2
  have hD : (Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : ℕ) ≠ 0 := by
    refine Nat.mul_ne_zero ?_ ?_
    · exact Nat.ne_of_gt (Nat.choose_pos hk1)
    · exact Nat.ne_of_gt (Nat.choose_pos hk2)
  have hsum_sub' : ∀ (Y a : Fin c → ℕ), (∀ j', a j' ≤ Y j') →
      (∑ j, (Y j - a j)) = (∑ j, Y j) - (∑ j, a j) := fun Y a h => sum_sub_of_le c Y a h
  -- ===== Fubini =====
  simp only [histogramTransitionC]
  have hFubini : (∑ X' ∈ validHistSetC c m r,
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
        then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
              ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
        else 0) =
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ∑ X' ∈ validHistSetC c m r,
          if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
          then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0 := by
    rw [Finset.sum_comm (s := validHistSetC c m r)
        (t := (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun a => (∑ j, (a j).val) = k))
        (f := fun X' a => ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
          if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
          then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (s := validHistSetC c m r)
        (t := (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k))
        (f := fun X' b => if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
          then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0)]
  rw [hFubini]
  -- ===== inner sum: per (a,b), ∑ X' → W/D =====
  have hinner : ∀ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∀ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
      (∑ X' ∈ validHistSetC c m r,
        if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
        then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
              ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
        else 0) =
      ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
        ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) := by
    intro a ha b hb
    have haa : ∑ j, (a j).val = k := by
      have := Finset.mem_filter.mp ha
      exact this.2
    have hbb : ∑ j, (b j).val = k := by
      have := Finset.mem_filter.mp hb
      exact this.2
    by_cases hw : ∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val = 0
    · have hw0 : (∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat).cast = 0 := by simp [hw]
      have hpos : ∀ X' ∈ validHistSetC c m r,
          (if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
           then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
           else 0) = 0 := by
        intro X' _
        by_cases hev : (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
        · rw [ite_eq_left hev]
          simp [hw]
        · rw [ite_eq_right hev]
      rw [Finset.sum_eq_zero hpos]
      simp [hw]
    · have hw' : ∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val ≠ 0 := hw
      -- per-j bounds from the nonzero numerator
      have hA : ∀ j, (a j).val ≤ (X j).val := by
        intro j
        by_contra h
        have hnot : (X j).val < (a j).val := by omega
        have hz : Nat.choose (X j).val (a j).val = 0 := Nat.choose_eq_zero_of_lt hnot
        have hW : ∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val = 0 := by
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (f := fun j => Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val) (by rw [hz]; ring)]
        exact hw' hW
      have hB : ∀ j, (b j).val ≤ r j - (X j).val := by
        intro j
        by_contra h
        have hnot : r j - (X j).val < (b j).val := by omega
        have hz : Nat.choose (r j - (X j).val) (b j).val = 0 := Nat.choose_eq_zero_of_lt hnot
        have hW : ∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val = 0 := by
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (f := fun j => Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val) (by rw [hz]; ring)]
        exact hw' hW
      -- per-j Fin bound
      have hbound : ∀ j, (X j).val - (a j).val + (b j).val ≤ m := by
        intro j
        have hsum' : (∑ j', (X j').val) = m := hsum
        have hXle_j : (X j).val ≤ m := by
          have := Finset.single_le_sum (f := fun j' => (X j').val) (fun j' _ => Nat.zero_le _) (Finset.mem_univ j)
          linarith
        have hbj : (b j).val ≤ k := by
          have := Finset.single_le_sum (f := fun j' => (b j').val) (fun j' _ => Nat.zero_le _) (Finset.mem_univ j)
          linarith
        have h3 : (∑ j' ∈ Finset.univ.erase j, (X j').val) = m - (X j).val := by
          have h := Finset.sum_erase_add Finset.univ (fun j' => (X j').val) (Finset.mem_univ j)
          rw [hsum] at h
          have hLj : (X j).val ≤ m := hXle_j
          omega
        have hbj2 : (b j).val ≤ (a j).val + (m - (X j).val) := by
          have h1 : ∑ j' ∈ Finset.univ.erase j, (a j').val + (a j).val = k := by
            rw [Finset.sum_erase_add Finset.univ (fun j' => (a j').val) (Finset.mem_univ j)]
            exact haa
          have h2 : (∑ j' ∈ Finset.univ.erase j, (a j').val) ≤ (∑ j' ∈ Finset.univ.erase j, (X j').val) :=
            Finset.sum_le_sum (fun j' _ => hA j')
          have h3' : (∑ j' ∈ Finset.univ.erase j, (X j').val) = m - (X j).val := h3
          have hkm : k ≤ m := by
            have h_le : (∑ j', (a j').val) ≤ (∑ j', (X j').val) := Finset.sum_le_sum (fun j' _ => hA j')
            omega
          have hbj : (b j).val ≤ k := hbj
          omega
        have hbound_j : (X j).val - (a j).val + (b j).val ≤ m := by
          have hbj3 := hbj2
          omega
        exact hbound_j
      -- the shift construction
      have shiftvalid : ∃ X' ∈ validHistSetC c m r, ∀ j, (X' j).val = (X j).val - (a j).val + (b j).val := by
        have hbound_j' : ∀ j, (X j).val - (a j).val + (b j).val ≤ m := hbound
        refine ⟨fun j => ⟨(X j).val - (a j).val + (b j).val, by have := hbound_j' j; omega⟩, ?_, fun j => rfl⟩
        simp only [validHistSetC, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun j => ?_⟩
        · -- sum = m
          have hsum_a : ∑ j, ((X j).val - (a j).val) = (∑ j, (X j).val) - (∑ j, (a j).val) :=
            hsum_sub' ((fun j => (X j).val)) ((fun j => (a j).val)) hA
          have hsum_b : ∑ j, (b j).val = k := hbb
          rw [show (∑ j, ((X j).val - (a j).val + (b j).val)) =
              (∑ j, ((X j).val - (a j).val)) + (∑ j, (b j).val) from Finset.sum_add_distrib]
          rw [hsum_a, hsum, haa]
          omega
        · -- bound ≤ r j
          have hXle_j : (X j).val ≤ r j := hXle j
          have hB_j : (b j).val ≤ r j - (X j).val := hB j
          have hsub : (X j).val - (a j).val + (b j).val ≤ (r j) := by
            -- (X j).val - (a j).val ≤ (X j).val, so the total ≤ (X j).val + (b j).val ≤ r j
            have : (X j).val - (a j).val ≤ (X j).val := by omega
            -- (X j).val + (b j).val ≤ r j since (b j).val ≤ r j - (X j).val
            have hsub2 : (X j).val + (b j).val ≤ r j := by
              have h4 : (b j).val ≤ r j - (X j).val := hB_j
              have h5 : (X j).val + (b j).val ≤ (X j).val + (r j - (X j).val) := by omega
              have h6 : (X j).val + (r j - (X j).val) = r j := by omega
              omega
            -- total ≤ r j
            have hsub3 : (X j).val - (a j).val + (b j).val ≤ (X j).val + (b j).val := by omega
            omega
          exact hsub
      obtain ⟨H, hH, hv⟩ := shiftvalid
      have key : ∀ X' ∈ validHistSetC c m r,
          (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val) → X' = H := by
        intro X' _ hmatch
        funext j
        exact Fin.ext (by rw [hmatch j, hv j])
      rw [Finset.sum_eq_single H (fun X' hS hdiff => by
            rw [ite_eq_right (fun hmatch => by
              have h := key X' hS hmatch
              exact hdiff h)])
          (fun h => absurd hH h)]
      have hh : ∀ j, (H j).val = (X j).val - (a j).val + (b j).val := hv
      rw [ite_eq_left hh]
  -- ===== factorization =====
  rw [show (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ∑ X' ∈ validHistSetC c m r,
          if (∀ j, (X' j).val = (X j).val - (a j).val + (b j).val)
          then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0) =
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
          ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
    from Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))]
  -- ===== numerator factorization and Vandermonde =====
  have hnum_split : ∀ a b : Fin c → Fin (k + 1),
      ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
        ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) =
      ((∏ j, Nat.choose (X j).val (a j).val : Nat) : Rat) *
      ((∏ j, Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
      ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) := by
    intro a b
    push_cast
    rw [Finset.prod_mul_distrib]
  have hc_nat : ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        (∏ j, Nat.choose (X j).val (a j).val : Nat) =
      Nat.choose m k := by
    have hk1' : k ≤ ∑ j, (X j).val := by rw [hsum]; exact hk1
    have key := fin_lumpedNum_sum_k c (fun j => (X j).val) k hk1' 
    have hsum_eq : (∑ j, (fun j => (X j).val) j) = ∑ j, (X j).val := rfl
    rw [hsum_eq] at key
    have hsum2 : ∑ j, (X j).val = m := hsum
    rw [hsum2] at key
    exact key
  have hd_nat : ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        (∏ j, Nat.choose (r j - (X j).val) (b j).val : Nat) =
      Nat.choose ((∑ j, r j) - m) k := by
    have hsum_r : ∑ j, (r j - (X j).val) = (∑ j, r j) - m := by
      rw [hsum_sub' (fun j => r j) (fun j => (X j).val) hXle]
      rw [hsum]
    have key := fin_lumpedNum_sum_k c (fun j => r j - (X j).val) k (by
      rw [hsum_r]; exact hk2)
    have hsum_r' : (∑ j, (fun j => r j - (X j).val) j) = ∑ j, (r j - (X j).val) := rfl
    rw [hsum_r'] at key
    rw [hsum_r] at key
    exact key
  have hc_rat : (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ((∏ j, Nat.choose (X j).val (a j).val : Nat) : Rat)) =
      (Nat.choose m k : Rat) := by
    rw [← Nat.cast_sum, hc_nat]
  have hd_rat : (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ((∏ j, Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat)) =
      (Nat.choose ((∑ j, r j) - m) k : Rat) := by
    rw [← Nat.cast_sum, hd_nat]
  have hsplit : ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
        ((∏ j, Nat.choose (X j).val (a j).val : Nat) : Rat) *
        ((∏ j, Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
        ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) =
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ((∏ j, Nat.choose (X j).val (a j).val : Nat) : Rat) *
          (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
            (fun b => (∑ j, (b j).val) = k),
            ((∏ j, Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
              ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    ring
  simp only [hnum_split]
  rw [hsplit, ← Finset.sum_mul, ← Finset.sum_div]
  rw [hc_rat, hd_rat]
  have e : (Nat.choose m k : Rat) * ((Nat.choose ((∑ j, r j) - m) k : Rat) / ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) =
      ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) / ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) := by
    push_cast
    ring
  rw [e]
  have hD' : ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) ≠ 0 := Nat.cast_ne_zero.mpr hD
  exact div_self hD'


/-! ## The general-`c` stationary-law identity (πK = π), per-category reweighting

The finite-`c` analogue of the two-pile per-category reweighting step: if
`a ≤ X` and `b ≤ r - X`, then
`choose r X * choose X a * choose (r - X) b =
  choose r (X - a + b) * choose (X - a + b) b * choose (r - (X - a + b)) a`.
Proof: multiply both sides by the common denominator
`a! * (X - a)! * b! * (r - X - b)!`; both reach `r!` by the factorial-cancellation
`choose n k * k! * (n - k)! = n!`; cancel by `mul_right_cancel₀`. -/

theorem choose_rewrite_cat (r X a b : Nat)
    (ha : a ≤ X) (hb : b ≤ r - X) (hXr0 : X ≤ r) :
    Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b =
    Nat.choose r (X - a + b) * Nat.choose (X - a + b) b * Nat.choose (r - (X - a + b)) a := by
  have hYle : X - a + b ≤ r := by omega
  have hYA : b ≤ X - a + b := by omega
  have hRYa : a ≤ r - (X - a + b) := by omega
  have hDpos : a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial ≠ 0 := by
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
      (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (X - a)))
      (Nat.factorial_ne_zero b)) (Nat.factorial_ne_zero (r - X - b))
  have hL : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) = r.factorial := by
    have hassoc : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
        (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
        Nat.choose r X * (Nat.choose X a * a.factorial * (X - a).factorial) *
          (Nat.choose (r - X) b * b.factorial * (r - X - b).factorial) := by ring
    rw [hassoc, Nat.choose_mul_factorial_mul_factorial ha, Nat.choose_mul_factorial_mul_factorial hb]
    exact Nat.choose_mul_factorial_mul_factorial hXr0
  have hR : (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b *
        Nat.choose (r - (X - a + b)) a) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) = r.factorial := by
    have h4 : Nat.choose (X - a + b) b * b.factorial * ((X - a + b) - b).factorial = (X - a + b).factorial :=
      Nat.choose_mul_factorial_mul_factorial hYA
    have h5 : Nat.choose (r - (X - a + b)) a * a.factorial * ((r - (X - a + b)) - a).factorial = (r - (X - a + b)).factorial :=
      Nat.choose_mul_factorial_mul_factorial hRYa
    have h6 : Nat.choose r (X - a + b) * (X - a + b).factorial * (r - (X - a + b)).factorial = r.factorial :=
      Nat.choose_mul_factorial_mul_factorial hYle
    have e1' : X - a = (X - a + b) - b := by omega
    have e2' : r - X - b = r - (X - a + b) - a := by omega
    have hassoc : (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b *
        Nat.choose (r - (X - a + b)) a) *
        (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
        Nat.choose r (X - a + b) * (Nat.choose (X - a + b) b * b.factorial * ((X - a + b) - b).factorial) *
          (Nat.choose (r - (X - a + b)) a * a.factorial * ((r - (X - a + b)) - a).factorial) := by
      rw [show (X - a).factorial = ((X - a + b) - b).factorial from congrArg Nat.factorial e1',
          show (r - X - b).factorial = (r - (X - a + b) - a).factorial from congrArg Nat.factorial e2']
      ring
    rw [hassoc, h4, h5]
    exact h6
  have hstep : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
      (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b * Nat.choose (r - (X - a + b)) a) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) := by
    rw [hL, hR]
  exact mul_right_cancel₀ hDpos hstep






/-! ## The general-`c` stationary-law inner collapse

For fixed `(a, b)` (total `k`), the only valid histogram satisfying the shift
`Y j = X j - a_j + b_j` is the candidate `H j = (Y_j - b_j) + a_j`; when `H` is
valid (bounds respected), the per-category reweighting identity (`choose_rewrite_cat`)
collapses `π(H)·W(H, a, b)` to `π(Y)·sw(Y)`; when `H` is not valid, every term of
the sum vanishes and `sw(Y) = 0`. -/

/-! ## Bad-case contradiction helper

For the shift equation `Y i = X i - a i + b i` summed over a `Fin c` index set,
if the shift has a component `X' j < a j` (bad), then a total-excess argument
yields `a j ≤ X' j` — contradiction. Work in `ℤ` to avoid truncated
subtraction. -/

theorem shift_badcase_contra (c : ℕ) (m k : ℕ)
    (Y X' : Fin c → Fin (m + 1)) (a b : Fin c → Fin (k + 1))
    (hYsum : ∑ i, (Y i).val = m)
    (hXsum : ∑ i, (X' i).val = m)
    (ha : ∑ i, (a i).val = k)
    (hb : ∑ i, (b i).val = k)
    (hmatch : ∀ i, (Y i).val = (X' i).val - (a i).val + (b i).val)
    (j : Fin c) (hlt : (X' j).val < (a j).val)
    (hk1 : k ≤ m) :
    False := by
  -- per-i max identity
  have hY_shift_max : ∀ i, (Y i).val = max ((X' i).val - (a i).val) 0 + (b i).val := by
    intro i
    have h := hmatch i
    omega
  -- total identity: ∑ max(X' i - a i) 0 = ∑ Y - ∑ b = m - k
  have hsum_max_eq : ∑ i, max ((X' i).val - (a i).val) 0 = m - k := by
    have h1 : ∑ i, (Y i).val = ∑ i, (max ((X' i).val - (a i).val) 0 + (b i).val) :=
      Finset.sum_congr rfl (fun i _ => hY_shift_max i)
    rw [Finset.sum_add_distrib, hYsum, hb] at h1
    omega
  -- erased-max identity: ∑ erase max = m - k (max(X' j - a j) = 0)
  have hmax_j : max ((X' j).val - (a j).val) 0 = 0 := by omega
  have htotal_erase : ∑ i ∈ Finset.univ.erase j, max ((X' i).val - (a i).val) 0 = m - k := by
    have h1 : ∑ i, max ((X' i).val - (a i).val) 0 =
        ∑ i ∈ Finset.univ.erase j, max ((X' i).val - (a i).val) 0 +
          max ((X' j).val - (a j).val) 0 := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun i => max ((X' i).val - (a i).val) 0) (Finset.mem_univ j)]
    rw [hmax_j] at h1
    rw [hsum_max_eq] at h1
    omega
  -- erased sums in ℤ
  have hX_erase : ∑ i ∈ Finset.univ.erase j, ((X' i).val : ℤ) =
      (m : ℤ) - ((X' j).val : ℤ) := by
    have h1 : ∑ i ∈ Finset.univ.erase j, (X' i).val + (X' j).val = ∑ i, (X' i).val := by
      rw [← Finset.sum_erase_add Finset.univ (fun i => (X' i).val) (Finset.mem_univ j)]
    rw [hXsum] at h1
    have h2 : ∑ i ∈ Finset.univ.erase j, (X' i).val = m - (X' j).val := by omega
    have h3 : (↑(∑ i ∈ Finset.univ.erase j, (X' i).val) : ℤ) =
        ∑ i ∈ Finset.univ.erase j, ((X' i).val : ℤ) := by
      rw [Nat.cast_sum]
    rw [← h3, h2]
    apply Int.natCast_sub (by omega)
  have ha_erase : ∑ i ∈ Finset.univ.erase j, ((a i).val : ℤ) =
      (k : ℤ) - ((a j).val : ℤ) := by
    have h1 : ∑ i ∈ Finset.univ.erase j, (a i).val + (a j).val = ∑ i, (a i).val := by
      rw [← Finset.sum_erase_add Finset.univ (fun i => (a i).val) (Finset.mem_univ j)]
    rw [ha] at h1
    have h2 : ∑ i ∈ Finset.univ.erase j, (a i).val = k - (a j).val := by omega
    have h3 : (↑(∑ i ∈ Finset.univ.erase j, (a i).val) : ℤ) =
        ∑ i ∈ Finset.univ.erase j, ((a i).val : ℤ) := by
      rw [Nat.cast_sum]
    rw [← h3, h2]
    apply Int.natCast_sub (by omega)
  -- per-i cast
  have hmax_cast : ∀ i, ((max ((X' i).val - (a i).val) 0 : ℕ) : ℤ) =
      max (((X' i).val : ℤ) - ((a i).val : ℤ)) 0 := by
    intro i
    by_cases hge : (X' i).val ≥ (a i).val
    · have h2 : max ((X' i).val - (a i).val) 0 = (X' i).val - (a i).val := by omega
      rw [h2]
      have h3 : (↑((X' i).val - (a i).val) : ℤ) = ((X' i).val : ℤ) - ((a i).val : ℤ) := by
        apply Int.natCast_sub (by omega)
      rw [h3]
      have h4 : ((X' i).val : ℤ) - ((a i).val : ℤ) ≥ 0 := by omega
      rw [max_eq_left h4]
    · have h2 : max ((X' i).val - (a i).val) 0 = 0 := by omega
      rw [h2]
      show (0 : ℤ) = max (((X' i).val : ℤ) - ((a i).val : ℤ)) 0
      have h4 : ((X' i).val : ℤ) - ((a i).val : ℤ) ≤ 0 := by omega
      rw [max_eq_right h4]
  have hmax_erase_int : ∑ i ∈ Finset.univ.erase j, ((max ((X' i).val - (a i).val) 0 : ℕ) : ℤ) =
      (m : ℤ) - (k : ℤ) := by
    have hcast : (↑(∑ i ∈ Finset.univ.erase j, max ((X' i).val - (a i).val) 0) : ℤ) =
        (m : ℤ) - (k : ℤ) := by
      rw [htotal_erase]
      apply Int.natCast_sub (hk1)
    rw [Nat.cast_sum] at hcast
    exact hcast
  have hmax_erase_int2 : ∑ i ∈ Finset.univ.erase j, max (((X' i).val : ℤ) - ((a i).val : ℤ)) 0 =
      (m : ℤ) - (k : ℤ) := by
    have h2 : ∑ i ∈ Finset.univ.erase j, max (((X' i).val : ℤ) - ((a i).val : ℤ)) 0 =
        ∑ i ∈ Finset.univ.erase j, ((max ((X' i).val - (a i).val) 0 : ℕ) : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hmax_cast i).symm
    rw [← h2] at hmax_erase_int
    exact hmax_erase_int
  -- universal inequality
  have hle_erase : (∑ i ∈ Finset.univ.erase j, max (((X' i).val : ℤ) - ((a i).val : ℤ)) 0) ≥
      ∑ i ∈ Finset.univ.erase j, (((X' i).val : ℤ) - ((a i).val : ℤ)) := by
    apply Finset.sum_le_sum
    intro i _
    exact le_max_left _ _
  -- chain
  have hchain : (m : ℤ) - (k : ℤ) ≥ (m : ℤ) - ((X' j).val : ℤ) -
      ((k : ℤ) - ((a j).val : ℤ)) := by
    have h1 : (m : ℤ) - (k : ℤ) ≥ ∑ i ∈ Finset.univ.erase j, (((X' i).val : ℤ) - ((a i).val : ℤ)) := by
      rw [hmax_erase_int2] at hle_erase
      exact hle_erase
    have h2 : ∑ i ∈ Finset.univ.erase j, (((X' i).val : ℤ) - ((a i).val : ℤ)) =
        (∑ i ∈ Finset.univ.erase j, ((X' i).val : ℤ)) - (∑ i ∈ Finset.univ.erase j, ((a i).val : ℤ)) := by
      rw [Finset.sum_sub_distrib]
    rw [h2, hX_erase, ha_erase] at h1
    exact h1
  -- contradiction: a j ≤ X' j vs X' j < a j
  have hfinal : ((a j).val : ℤ) ≤ ((X' j).val : ℤ) := by omega
  omega

theorem stationary_inner_C (m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (hm : m ≤ ∑ j, r j) (hk1 : k ≤ m) (hk2 : k ≤ (∑ j, r j) - m) :
    ∀ (Y : Fin c → Fin (m + 1)) (hY : Y ∈ validHistSetC c m r)
    (a b : Fin c → Fin (k + 1))
    (ha : ∑ j, (a j).val = k)
    (hb : ∑ j, (b j).val = k),
    (∑ X ∈ validHistSetC c m r,
      if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
      then validHistPiC c m r X *
        ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
          ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
      else 0) =
    validHistPiC c m r Y *
      ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) /
        ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) := by
  intro Y hY a b ha hb
  rcases Finset.mem_filter.mp hY with ⟨_, hmem⟩
  have hYsum : ∑ j, (Y j).val = m := hmem.1
  have hYle : ∀ j, (Y j).val ≤ r j := hmem.2
  by_cases hbY : ∀ j, (b j).val ≤ (Y j).val
  · -- ===== main case: b ≤ Y componentwise =====
    have hHsum : ∑ j, ((Y j).val + (a j).val - (b j).val) = m := by
      have h1 : ∀ j, (Y j).val + (a j).val - (b j).val = ((Y j).val - (b j).val) + (a j).val := by
        intro j
        have hb1 := hbY j
        omega
      have h2 : ∑ j, (((Y j).val - (b j).val) + (a j).val) = m := by
        rw [Finset.sum_add_distrib]
        have h3 : ∑ j, ((Y j).val - (b j).val) = m - k := by
          rw [sum_sub_of_le c (fun j => (Y j).val) (fun j => (b j).val) hbY]
          rw [hYsum, hb]
        rw [h3, ha]
        omega
      have h4 : ∑ j, ((Y j).val + (a j).val - (b j).val) = ∑ j, (((Y j).val - (b j).val) + (a j).val) :=
        Finset.sum_congr rfl (fun j _ => h1 j)
      rw [h4]
      exact h2
    have hHle : ∀ j, (Y j).val + (a j).val - (b j).val ≤ m := by
      intro j
      have hHnonneg : ∀ j', 0 ≤ (Y j').val + (a j').val - (b j').val := by
        intro j'
        have hb1 := hbY j'
        omega
      have hsingle := Finset.single_le_sum (fun j' _ => hHnonneg j') (Finset.mem_univ j)
      rw [hHsum] at hsingle
      exact hsingle
    let H : Fin c → Fin (m + 1) := fun j => ⟨(Y j).val + (a j).val - (b j).val, by
      have h := hHle j
      omega⟩
    have hH_tot : ∑ j, (H j).val = m := by
      have h3 : ∀ j, (H j).val = (Y j).val + (a j).val - (b j).val := fun j => rfl
      have h4 : ∑ j, (H j).val = ∑ j, ((Y j).val + (a j).val - (b j).val) :=
        Finset.sum_congr rfl (fun j _ => h3 j)
      rw [h4]
      exact hHsum
    have hone : ∀ X' ∈ validHistSetC c m r,
        (∀ j, (Y j).val = (X' j).val - (a j).val + (b j).val) → X' = H := by
      intro X' hX' hmatch
      have hsumX' : ∑ i, (X' i).val = m := by
        rcases Finset.mem_filter.mp hX' with ⟨_, hm⟩
        exact hm.1
      funext j
      have hb1 := hbY j
      have h : (Y j).val = (X' j).val - (a j).val + (b j).val := hmatch j
      -- the per-j identity from the shift, given hbY
      have hXj : (X' j).val = (Y j).val + (a j).val - (b j).val := by
        -- cases on X' j ≥ a j
        by_cases hXge : (a j).val ≤ (X' j).val
        · omega
        · -- bad case: X' j < a j → contradiction via total-excess
          have hlt : (X' j).val < (a j).val := by omega
          have hfalse := shift_badcase_contra c m k Y X' a b hYsum hsumX' ha hb hmatch j hlt hk1
          exact False.elim hfalse
      exact Fin.ext hXj

    by_cases hHv : ∀ j, (H j).val ≤ r j
    · -- ===== H valid: the one-term collapse =====
      have hHvalid : H ∈ validHistSetC c m r := by
        simp only [validHistSetC, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hH_tot, hHv⟩
      have hh : ∀ j, (Y j).val = (H j).val - (a j).val + (b j).val := by
        intro j
        have hb1 := hbY j
        show (Y j).val = ((Y j).val + (a j).val - (b j).val) - (a j).val + (b j).val
        omega
      rw [Finset.sum_eq_single H (fun X' hX' hdiff => by
            rw [ite_eq_right (fun hmatch => by
              have h := hone X' hX' hmatch
              exact hdiff h)])
          (fun h => absurd hHvalid h)]
      rw [ite_eq_left hh]
      by_cases hw : (∏ j, Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val) = 0
      · -- hw = 0: every term is 0; sw(Y) = 0
        have h0ge : ∀ j, (a j).val ≤ (H j).val := by
          intro j
          have hb1 := hbY j
          show (a j).val ≤ (Y j).val + (a j).val - (b j).val
          omega
        obtain ⟨j₀, _, hj₀⟩ := Finset.prod_eq_zero_iff.mp hw
        have hz1 : Nat.choose (H j₀).val (a j₀).val = 0 ∨ Nat.choose (r j₀ - (H j₀).val) (b j₀).val = 0 :=
          (Nat.mul_eq_zero).mp hj₀
        have hmode_imp : ¬ Nat.choose (H j₀).val (a j₀).val = 0 := by
          intro hzero
          have hge := h0ge j₀
          have := Nat.choose_eq_zero_iff.mp hzero
          omega
        have hsecond : Nat.choose (r j₀ - (H j₀).val) (b j₀).val = 0 := by
          rcases hz1 with hz1 | hz1
          · exact absurd hz1 hmode_imp
          · exact hz1
        have hvanish : Nat.choose (r j₀ - (Y j₀).val) (a j₀).val = 0 := by
          have hlt : r j₀ - (H j₀).val < (b j₀).val := Nat.choose_eq_zero_iff.mp hsecond
          have hb1 := hbY j₀
          have hjj : (H j₀).val = (Y j₀).val + (a j₀).val - (b j₀).val := rfl
          have hlt2 : r j₀ - (Y j₀).val < (a j₀).val := by
            have hHv2 := hHv j₀
            have hb1 := hbY j₀
            have hjj : (H j₀).val = (Y j₀).val + (a j₀).val - (b j₀).val := rfl
            have hlt : r j₀ - (H j₀).val < (b j₀).val := Nat.choose_eq_zero_iff.mp hsecond
            have hYle2 : (Y j₀).val ≤ r j₀ := hYle j₀
            have hZZ : (r j₀ : ℤ) - ((Y j₀).val : ℤ) < (a j₀ : ℤ) := by omega
            have h_nz : (↑(r j₀ - (Y j₀).val) : ℤ) = (r j₀ : ℤ) - ((Y j₀).val : ℤ) := by
              apply Int.natCast_sub hYle2
            omega
          exact Nat.choose_eq_zero_iff.mpr hlt2
        have hswap : ∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ j₀)
          rw [hvanish]
          ring
        rw [hw, hswap]
        simp
      · -- hw ≠ 0: nondegenerate
        have hBb : ∀ j, (b j).val ≤ r j - (H j).val := by
          intro j
          by_contra hne
          have hgt : r j - (H j).val < (b j).val := by omega
          have hz := Nat.choose_eq_zero_iff.mpr hgt
          have hfactor0 : Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val = 0 := by
            rw [hz]; simp
          have hprod0 : (∏ j', Nat.choose (H j').val (a j').val * Nat.choose (r j' - (H j').val) (b j').val) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) hfactor0
          exact hw hprod0
        have ha : ∀ j, (a j).val ≤ (H j).val := by
          intro j
          have hb1 := hbY j
          show (a j).val ≤ (Y j).val + (a j).val - (b j).val
          omega
        have hnum_eq : (∏ j, Nat.choose (r j) (H j).val * Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val : Nat) =
            ∏ j, Nat.choose (r j) (Y j).val * Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val := by
          apply Finset.prod_congr rfl
          intro j _
          have hb1 := hbY j
          have hshift : (H j).val - (a j).val + (b j).val = (Y j).val := by
            show ((Y j).val + (a j).val - (b j).val) - (a j).val + (b j).val = (Y j).val
            omega
          have hij := choose_rewrite_cat (r j) (H j).val (a j).val (b j).val (ha j) (hBb j) (hHv j)
          rw [hshift] at hij
          exact hij
        -- assemble the LHS product
        have hL : (∏ j, Nat.choose (r j) (H j).val) *
            (∏ j, Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val) =
            ∏ j, Nat.choose (r j) (H j).val * Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro j _
          ring
        have hR : (∏ j, Nat.choose (r j) (Y j).val) *
            (∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val) =
            ∏ j, Nat.choose (r j) (Y j).val * Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val := by
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro j _
          ring
        have hnum : (∏ j, Nat.choose (r j) (H j).val) *
            (∏ j, Nat.choose (H j).val (a j).val * Nat.choose (r j - (H j).val) (b j).val) =
            (∏ j, Nat.choose (r j) (Y j).val) *
            (∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val) := by
          rw [hL, hR, hnum_eq]
        -- the arithmetic
        simp only [validHistPiC]
        have hNpos : (Nat.choose (∑ j, r j) m : Rat) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (show m ≤ ∑ j, r j from hm)))
        have hDpos : ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos hk1))
            (Nat.ne_of_gt (Nat.choose_pos hk2)))
        field_simp
        exact_mod_cast hnum
    · -- H not valid: sum = 0, sw(Y) = 0
      push_neg at hHv
      obtain ⟨j₀, hHv0⟩ := hHv
      have hH_violation : (H j₀).val ≥ r j₀ + 1 := by omega
      have hY_zero_factor : Nat.choose (r j₀ - (Y j₀).val) (a j₀).val = 0 := by
        have hlt : r j₀ - (Y j₀).val < (a j₀).val := by
          have hH : (H j₀).val = (Y j₀).val + (a j₀).val - (b j₀).val := rfl
          have hb1 := hbY j₀
          have hYle2 := hYle j₀
          omega
        exact Nat.choose_eq_zero_iff.mpr hlt
      have hswap_zero : (∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j₀)
        rw [hY_zero_factor]
        ring
      have hsum_zero : (∑ X ∈ validHistSetC c m r,
          if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
          then validHistPiC c m r X *
            ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
              ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro X hX
        by_cases hshift : ∀ j, (Y j).val = (X j).val - (a j).val + (b j).val
        · have hX_eq_H : X = H := hone X hX hshift
          have hH_valid : H ∈ validHistSetC c m r := hX_eq_H ▸ hX
          have hH_ge : (H j₀).val ≤ r j₀ := by
            rcases Finset.mem_filter.mp hH_valid with ⟨_, hmem_H⟩
            exact hmem_H.2 j₀
          omega
        · simp [hshift]
      rw [hsum_zero, hswap_zero]
      simp
  · -- ¬(b ≤ Y): sum = 0, sw(Y) = 0
    push_neg at hbY
    obtain ⟨j₀, hj₀⟩ := hbY
    -- sw(Y) = 0: choose (Y j₀).val (b j₀).val = 0 since b j₀ > Y j₀
    have hchoose0 : Nat.choose (Y j₀).val (b j₀).val = 0 := by
      apply Nat.choose_eq_zero_iff.mpr
      omega
    have hswap_zero : (∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      rw [hchoose0]
      ring
    -- sum = 0: no valid X satisfies the shift
    have hsum_zero : (∑ X ∈ validHistSetC c m r,
        if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
        then validHistPiC c m r X *
          ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
            ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro X hX
      by_cases hshift : ∀ j, (Y j).val = (X j).val - (a j).val + (b j).val
      · have hXsum : ∑ i, (X i).val = m := by
          rcases Finset.mem_filter.mp hX with ⟨_, hm⟩
          exact hm.1
        have hlt : (X j₀).val < (a j₀).val := by
          have h := hshift j₀
          have hb1 := hj₀
          omega
        have hfalse := shift_badcase_contra c m k Y X a b hYsum hXsum ha hb hshift j₀ hlt hk1
        exact False.elim hfalse
      · simp [hshift]
    rw [hsum_zero, hswap_zero]
    simp

/-- **The general-`c` π-stationarity identity**: the general-`c` histogram-level
exchange kernel preserves the lumped π law — `∑_X π(X) · K(X, Y) = π(Y)` for every
valid target `Y`.  Outer assembly from the landed inner collapse `stationary_inner_C`:
Fubini over the `(X, a, b)` triple, the one-term collapse, then the two Vandermonde-type
factorizations over the `b`-sum (`choose m k`) and the `a`-sum (`choose (Σ r − m) k`),
which cancel with the division by the universal denominator `D`. -/
theorem histogramTransitionC_stationary (c : ℕ) (m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (hm : m ≤ ∑ j, r j) (hk1 : k ≤ m) (hk2 : k ≤ (∑ j, r j) - m)
    (Y : Fin c → Fin (m + 1)) (hY : Y ∈ validHistSetC c m r) :
    ∑ X ∈ validHistSetC c m r,
      validHistPiC c m r X * histogramTransitionC c m r k X Y = validHistPiC c m r Y := by
  have hsum : ∑ j, (Y j).val = m := (Finset.mem_filter.mp hY).2.1
  have hYle : ∀ j, (Y j).val ≤ r j := (Finset.mem_filter.mp hY).2.2
  -- the a-carrier Vandermonde identity (for the b-sum factor)
  have hc_nat : ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun b => (∑ j, (b j).val) = k),
      ∏ j, Nat.choose (Y j).val (b j).val = Nat.choose m k := by
    have hX : k ≤ ∑ j, (Y j).val := by rw [hsum]; exact hk1
    have h := fin_lumpedNum_sum_k c (fun j => (Y j).val) k hX
    simpa [hsum] using h
  -- the a-carrier Vandermonde identity (for the a-sum factor)
  have hd_nat : ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun a => (∑ j, (a j).val) = k),
      ∏ j, Nat.choose (r j - (Y j).val) (a j).val = Nat.choose ((∑ j, r j) - m) k := by
    have hsub : ∑ j, (r j - (Y j).val) = (∑ j, r j) - m := by
      have h'' := sum_sub_of_le c (fun j => r j) (fun j => (Y j).val) hYle
      simpa [hsum] using h''
    have hX : k ≤ ∑ j, (r j - (Y j).val) := by rw [hsub]; exact hk2
    have h := fin_lumpedNum_sum_k c (fun j => r j - (Y j).val) k hX
    simpa [hsub] using h
  have hc_rat : (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun b => (∑ j, (b j).val) = k),
      ((∏ j, Nat.choose (Y j).val (b j).val : Nat) : Rat)) = (Nat.choose m k : Rat) := by
    rw [← Nat.cast_sum, hc_nat]
  have hd_rat : (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
      (fun a => (∑ j, (a j).val) = k),
      ((∏ j, Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat)) =
      (Nat.choose ((∑ j, r j) - m) k : Rat) := by
    rw [← Nat.cast_sum, hd_nat]
  have hD : (Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) ≠ 0 :=
    Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos hk1)) (Nat.ne_of_gt (Nat.choose_pos hk2))
  have hD_rat : ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr hD
  -- ===== Fubini: swap the X sum with the (a, b) sums =====
  simp only [histogramTransitionC]
  have hFubini : (∑ X ∈ validHistSetC c m r, validHistPiC c m r X *
        ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun a => (∑ j, (a j).val) = k),
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
          if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
          then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
          else 0) =
      ∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ∑ X ∈ validHistSetC c m r, validHistPiC c m r X *
          (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
           then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
           else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := validHistSetC c m r)
        (t := (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun a => (∑ j, (a j).val) = k))
        (f := fun X a => ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k), validHistPiC c m r X *
            (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
             then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
             else 0))]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm (s := validHistSetC c m r)
        (t := (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k))
        (f := fun X b => validHistPiC c m r X *
          (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
           then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
           else 0))]
  rw [hFubini]
  -- ===== inner collapse: ∑ X over the ite, per (a, b) =====
  have hinner : ∀ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      ∀ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
      (∑ X ∈ validHistSetC c m r, validHistPiC c m r X *
        (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
         then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
         else 0)) =
      validHistPiC c m r Y *
        ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) /
          ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) := by
    intro a ha b hb
    have ha_k : ∑ j, (a j).val = k := (Finset.mem_filter.mp ha).2
    have hb_k : ∑ j, (b j).val = k := (Finset.mem_filter.mp hb).2
    have hstep : ∀ X ∈ validHistSetC c m r, validHistPiC c m r X *
        (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
         then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
         else 0) =
        (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
         then validHistPiC c m r X *
                ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                  ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
         else 0) := by
      intro X _
      by_cases hcond : ∀ j, (Y j).val = (X j).val - (a j).val + (b j).val
      · rw [ite_eq_left hcond, ite_eq_left hcond]
        ring
      · rw [ite_eq_right hcond, ite_eq_right hcond]
        ring
    have step2 : (∑ X ∈ validHistSetC c m r, validHistPiC c m r X *
        (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
         then ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
         else 0)) =
        ∑ X ∈ validHistSetC c m r,
          (if (∀ j, (Y j).val = (X j).val - (a j).val + (b j).val)
           then validHistPiC c m r X *
                ((∏ j, Nat.choose (X j).val (a j).val * Nat.choose (r j - (X j).val) (b j).val : Nat) : Rat) /
                  ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)
           else 0) :=
      Finset.sum_congr rfl hstep
    rw [step2]
    exact stationary_inner_C m r k hm hk1 hk2 Y hY a b ha_k hb_k
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hinner a ha b hb))]
  -- ===== re-factor: π(Y)/D * ∑ a, ∑ b, sw(a, b) =====
  have hstep_a : ∀ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        validHistPiC c m r Y *
          ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) /
            ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) =
      validHistPiC c m r Y / ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) *
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
            ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) := by
    intro a _
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        validHistPiC c m r Y *
          ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) /
            ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) =
        (validHistPiC c m r Y / ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) *
          ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) := by
      intro b _
      field_simp
    have h3 : (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        validHistPiC c m r Y *
          ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) /
            ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) =
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
          (validHistPiC c m r Y / ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat)) *
            ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) :=
      Finset.sum_congr rfl h2
    rw [h3, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a ha => hstep_a a ha)]
  rw [← Finset.mul_sum]
  -- ===== factor the b-sum and the a-sum =====
  have hb_factor : ∀ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
      (∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat)) =
      ((∏ j, Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) *
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
            ((∏ j, Nat.choose (Y j).val (b j).val : Nat) : Rat) := by
    intro a _
    have hfactored : ∀ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
        ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) =
          ((∏ j, Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat) * ((∏ j, Nat.choose (Y j).val (b j).val : Nat) : Rat) := by
      intro b _
      push_cast
      rw [Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl hfactored, ← Finset.mul_sum]
  have hsw_factor : (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
          (fun b => (∑ j, (b j).val) = k),
          ((∏ j, Nat.choose (Y j).val (b j).val * Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat)) =
      (∑ a ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun a => (∑ j, (a j).val) = k),
        ((∏ j, Nat.choose (r j - (Y j).val) (a j).val : Nat) : Rat)) *
      ∑ b ∈ (Finset.univ : Finset (Fin c → Fin (k + 1))).filter
        (fun b => (∑ j, (b j).val) = k),
          ((∏ j, Nat.choose (Y j).val (b j).val : Nat) : Rat) := by
    rw [Finset.sum_congr rfl (fun a ha => hb_factor a ha), Finset.sum_mul]
  rw [hsw_factor, hd_rat, hc_rat]
  -- ===== final assembly =====
  have hD' : ((Nat.choose m k * Nat.choose ((∑ j, r j) - m) k : Nat) : Rat) =
      (Nat.choose m k : Rat) * (Nat.choose ((∑ j, r j) - m) k : Rat) := by
    push_cast
    ring
  simp only [validHistPiC]
  rw [hD']
  have h1 : (Nat.choose m k : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk1))
  have h2 : (Nat.choose ((∑ j, r j) - m) k : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hk2))
  have h3 : (Nat.choose (∑ j, r j) m : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hm))
  field_simp

/-- **General-`c` capstone: the histogram-level exchange kernel is a stochastic,
π-preserving kernel over the valid histogram carrier.**  The three landed pillars —
the row-sum-1 over the valid carrier, the πK = π stationarity over the same carrier,
and the π law's total mass — assembled as one named `And.intro`, the general-`c`
analogue of the two-pile `histogramExchange_stochastic_stationary`. -/
theorem histogramTransitionC_stochastic_stationary (c m : ℕ) (r : Fin c → ℕ) (k : ℕ)
    (hm : m ≤ ∑ j, r j) (hk1 : k ≤ m) (hk2 : k ≤ (∑ j, r j) - m)
    (X Y : Fin c → Fin (m + 1))
    (hX : X ∈ validHistSetC c m r) (hY : Y ∈ validHistSetC c m r) :
    (∑ X' ∈ validHistSetC c m r, histogramTransitionC c m r k X X') = 1 ∧
    (∑ X ∈ validHistSetC c m r, validHistPiC c m r X * histogramTransitionC c m r k X Y) =
      validHistPiC c m r Y ∧
    (∑ X ∈ validHistSetC c m r, validHistPiC c m r X) = 1 :=
  ⟨histogramTransitionC_rowSum c m r k hm hk1 hk2 X hX,
    histogramTransitionC_stationary c m r k hm hk1 hk2 Y hY,
    validHistPiC_mass c m r hm⟩

end Shufflemath.FiniteDeck
