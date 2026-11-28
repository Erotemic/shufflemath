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

end Shufflemath.FiniteDeck
