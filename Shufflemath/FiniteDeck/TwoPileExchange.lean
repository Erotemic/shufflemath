module

public import Shufflemath.BernoulliLaplace
public import Shufflemath.FiniteDeck.Gate6FiniteGSR
public meta import Shufflemath.BernoulliLaplace
public meta import Shufflemath.TotalVariation
public meta import Shufflemath.FiniteDeck.Gate6FiniteGSR
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The general two-pile exchange chain (A3 certification, increment 1)

The deterministic N = 99 certificate (`DeterministicCutCertificate`,
`DeterministicFamily99`) pins the three-exchange tail at the literal constant
`q3` via the `Fin 50` Commander engine in `BernoulliLaplace`.  That engine is
specialized: states are `Fin 50` with `leftCount x = x.val + 1`, and the
constants 99/50/25 are baked in.

This module builds the *general* two-pile exchange chain on top of
`BernoulliLaplace.transitionWeight`:

* `ExchangeState m` models the number `x` of original-left cards in the left
  pile of an `n`-card deck split into piles of size `m` and `n - m`;
* `exchangeMatrix n m k` is the exact exchange kernel for exchanging `k` cards
  from each pile;
* `exchangeTarget n m` is the hypergeometric stationary law;
* `exchangeChainTV n m k X` is the exact TV distance after `X` exchanges from
  complete segregation, computed by a materialized array engine (the
  `commanderRun25` pattern) so `native_decide` certificates stay cheap.

The structural core is `exchange_transitionNumerator_sum`: for every feasible
macrostate `x` (i.e. `x ≤ m` and `m - x ≤ n - m`) the transition numerators
sum to the denominator, by two applications of `nat_vandermonde`.  This gives
`exchangeMatrix_rowStochastic` on feasible rows, which is what the A3
telescope assembly (increment 2) needs to convert per-phase exchange bounds
into a full-chain TV bound.

Instance certificates pin the bridge to the existing N = 99 literal:
`exchangeChainTV 99 50 25 3 = q3`, so the general definition inherits the
Python-verified value (`tests/test_deterministic_fixed_cut.py` pins `q3`
against `fixed_exchange_tv(99, 50, 25, 3)`).

Deferred to later increments (see the proof-strategy doc): `exchangeTarget_sum`
(the target is a distribution, via Vandermonde plus a Fin/range reindex), the
general stationarity theorem (detailed balance), and the telescope assembly
mirroring `deterministic99IdealList_tv_le_q3`.
-/

open Finset

/-- Vandermonde's convolution for natural-number binomial coefficients, via
Mathlib's antidiagonal form `Nat.add_choose_eq`. -/
theorem nat_vandermonde (p q r : Nat) :
    ∑ i ∈ Finset.range (r + 1), Nat.choose p i * Nat.choose q (r - i)
      = Nat.choose (p + q) r := by
  rw [Nat.add_choose_eq p q r,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Macrostate of the two-pile exchange chain: `x.val` is the number of
original-left cards currently in the left pile. -/
abbrev ExchangeState (m : Nat) := Fin (m + 1)

/-- Exact exchange kernel for exchanging `k` cards from each pile of an
`n`-card deck split as `m` / `n - m`: the Bernoulli--Laplace transition
weight at the raw state counts. -/
def exchangeMatrix (n m k : Nat) : Matrix (ExchangeState m) (ExchangeState m) Rat :=
  fun x y => BernoulliLaplace.transitionWeight n m k x.val y.val

/-- Hypergeometric stationary law of the two-pile chain. -/
def exchangeTarget (n m : Nat) : ExchangeState m → Rat :=
  fun x =>
    ((Nat.choose m x.val * Nat.choose (n - m) (m - x.val) : Nat) : Rat) /
      (Nat.choose n m : Rat)

/-- Complete segregation: all `m` original-left cards start in the left pile. -/
def exchangeInitial (m : Nat) : ExchangeState m → Rat :=
  fun x => if x.val = m then 1 else 0

/-! ## Materialized certificate engine (the `commanderRun25` pattern) -/

/-- Materialized exact rational vector. -/
abbrev ExchangeArray := Array Rat

/-- Materialized exact rational transition table. -/
abbrev ExchangeTable := Array (Array Rat)

/-- Materialize the exact exchange matrix exactly once. -/
def exchangeTable (n m k : Nat) : ExchangeTable :=
  Array.ofFn fun x : ExchangeState m =>
    Array.ofFn fun y : ExchangeState m => exchangeMatrix n m k x y

/-- Materialized segregated initial distribution. -/
def exchangeInitialArray (m : Nat) : ExchangeArray :=
  Array.ofFn (exchangeInitial m)

/-- Materialized hypergeometric stationary distribution. -/
def exchangeTargetArray (n m : Nat) : ExchangeArray :=
  Array.ofFn (exchangeTarget n m)

/-- Read a materialized vector at the canonical state index. -/
@[inline]
def exchangeArrayGet (m : Nat) (p : ExchangeArray) (x : ExchangeState m) : Rat :=
  p[x.val]!

/-- One exact Markov step on materialized arrays. -/
def stepExchangeArray (m : Nat) (P : ExchangeTable) (p : ExchangeArray) :
    ExchangeArray :=
  Array.ofFn fun y : ExchangeState m =>
    Finset.sum Finset.univ fun x : ExchangeState m =>
      exchangeArrayGet m p x * (P[x.val]!)[y.val]!

/-- Repeated exact evolution using materialized intermediate vectors. -/
def runExchangeArray (m : Nat) : Nat → ExchangeTable → ExchangeArray → ExchangeArray
  | 0, _, p => p
  | t + 1, P, p => runExchangeArray m t P (stepExchangeArray m P p)

/-- Run the exchange chain from complete segregation.  The local `let`s force
the matrix and initial vector to be materialized values shared by all steps. -/
def exchangeRun (n m k : Nat) (X : Nat) : ExchangeArray :=
  let P := exchangeTable n m k
  let p0 := exchangeInitialArray m
  runExchangeArray m X P p0

/-- View a materialized exchange vector through the function API used by
`vectorTV`. -/
def exchangeArrayAsVector (m : Nat) (p : ExchangeArray) : ExchangeState m → Rat :=
  fun x => exchangeArrayGet m p x

/-- Exact TV distance after `X` exchanges of `k` cards from complete
segregation, against the hypergeometric target. -/
def exchangeChainTV (n m k : Nat) (X : Nat) : Rat :=
  vectorTV (exchangeArrayAsVector m (exchangeRun n m k X)) (exchangeTarget n m)

/-! ## Structural core: row sums of the transition numerators -/

/-- Reindexing lemma: the guarded double-counting sum over target states
`y ∈ [0, m]` collapses to the unguarded sum over the return count
`b ∈ [0, k]`.  The hypothesis `x ≤ m` keeps the exchange window
`[x - a, x - a + k]` inside `[0, m]` in the main case. -/
private theorem sum_g_aux (n m k x a : Nat) (hx : x ≤ m) :
    (∑ y ∈ Finset.range (m + 1),
      if _h : x - a ≤ y then
        if y - (x - a) ≤ k then
          Nat.choose x a * Nat.choose (m - x) (k - a) *
            Nat.choose (m - x) (y - (x - a)) *
            Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
        else
          0
      else
        0)
      =
    ∑ b ∈ Finset.range (k + 1),
      Nat.choose x a * Nat.choose (m - x) (k - a) * Nat.choose (m - x) b *
        Nat.choose ((n - m) - (m - x)) (k - b) := by
  by_cases hxa : a ≤ x
  · by_cases hka : k - a ≤ m - x
    · -- Main case: the window `[x - a, x - a + k]` sits inside `[0, m]`.
      have hwin : x - a + k ≤ m := by omega
      have hsup : Finset.Ico (x - a) (x - a + k + 1) ⊆ Finset.range (m + 1) := by
        intro y hy
        rw [Finset.mem_Ico] at hy
        exact Finset.mem_range.mpr (by omega)
      have hzero :
          ∀ y ∈ Finset.range (m + 1),
            y ∉ Finset.Ico (x - a) (x - a + k + 1) →
              (if _h : x - a ≤ y then
                if y - (x - a) ≤ k then
                  Nat.choose x a * Nat.choose (m - x) (k - a) *
                    Nat.choose (m - x) (y - (x - a)) *
                    Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
                else
                  0
               else
                 0)
                = 0 := by
        intro y _ hny
        rw [Finset.mem_Ico] at hny
        split_ifs
        · exfalso
          exact hny ⟨by omega, by omega⟩
        · rfl
        · rfl
      rw [← Finset.sum_subset hsup hzero]
      have hclean :
          (∑ y ∈ Finset.Ico (x - a) (x - a + k + 1),
            if _h : x - a ≤ y then
              if y - (x - a) ≤ k then
                Nat.choose x a * Nat.choose (m - x) (k - a) *
                  Nat.choose (m - x) (y - (x - a)) *
                  Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
              else
                0
             else
               0)
            =
          ∑ y ∈ Finset.Ico (x - a) (x - a + k + 1),
            Nat.choose x a * Nat.choose (m - x) (k - a) *
              Nat.choose (m - x) (y - (x - a)) *
              Nat.choose ((n - m) - (m - x)) (k - (y - (x - a))) := by
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [Finset.mem_Ico] at hy
        split_ifs
        · rfl
        · exfalso
          omega
        · exfalso
          omega
      rw [hclean]
      refine Finset.sum_bij (fun (y : Nat) _ => y - (x - a)) ?_ ?_ ?_ ?_
      · intro y hy
        rw [Finset.mem_Ico] at hy
        exact Finset.mem_range.mpr (by omega)
      · intro y₁ hy₁ y₂ hy₂ h
        rw [Finset.mem_Ico] at hy₁ hy₂
        omega
      · intro b hb
        rw [Finset.mem_range] at hb
        exact ⟨b + (x - a), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro y _
        rfl
    · -- Degenerate case `k - a > m - x`: the factor `C(m - x, k - a)` vanishes.
      have h0 : Nat.choose (m - x) (k - a) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hL :
          (∑ y ∈ Finset.range (m + 1),
            if _h : x - a ≤ y then
              if y - (x - a) ≤ k then
                Nat.choose x a * Nat.choose (m - x) (k - a) *
                  Nat.choose (m - x) (y - (x - a)) *
                  Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
              else
                0
             else
               0)
            = 0 :=
        Finset.sum_eq_zero (fun y _ => by split_ifs <;> simp [h0])
      have hR :
          (∑ b ∈ Finset.range (k + 1),
            Nat.choose x a * Nat.choose (m - x) (k - a) * Nat.choose (m - x) b *
              Nat.choose ((n - m) - (m - x)) (k - b))
            = 0 :=
        Finset.sum_eq_zero (fun b _ => by simp [h0])
      exact hL.trans hR.symm
  · -- Degenerate case `a > x`: the factor `C(x, a)` vanishes.
    have h0 : Nat.choose x a = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    have hL :
        (∑ y ∈ Finset.range (m + 1),
          if _h : x - a ≤ y then
            if y - (x - a) ≤ k then
              Nat.choose x a * Nat.choose (m - x) (k - a) *
                Nat.choose (m - x) (y - (x - a)) *
                Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
            else
              0
           else
             0)
          = 0 :=
      Finset.sum_eq_zero (fun y _ => by split_ifs <;> simp [h0])
    have hR :
        (∑ b ∈ Finset.range (k + 1),
          Nat.choose x a * Nat.choose (m - x) (k - a) * Nat.choose (m - x) b *
            Nat.choose ((n - m) - (m - x)) (k - b))
          = 0 :=
      Finset.sum_eq_zero (fun b _ => by simp [h0])
    exact hL.trans hR.symm

/-- **Row-stochasticity core.**  For every feasible macrostate `x` of the
two-pile chain (`x ≤ m` and `m - x ≤ n - m`) the transition numerators sum to
the denominator `C(m, k) * C(n - m, k)`: the outer count is one Vandermonde
convolution `C(x, k) ⛆ C(m - x, k) = C(m, k)` and the inner count is
`C(m - x, k) ⛆ C((n - m) - (m - x), k) = C(n - m, k)`. -/
theorem exchange_transitionNumerator_sum (n m k x : Nat)
    (hx : x ≤ m) (hxl : m - x ≤ n - m) :
    ∑ y ∈ Finset.range (m + 1), BernoulliLaplace.transitionNumerator n m k x y
      = BernoulliLaplace.transitionDenominator n m k := by
  simp only [BernoulliLaplace.transitionNumerator, BernoulliLaplace.transitionDenominator]
  rw [Finset.sum_comm]
  trans ∑ a ∈ Finset.range (k + 1),
      (Nat.choose x a * Nat.choose (m - x) (k - a)) *
      ∑ b ∈ Finset.range (k + 1),
        Nat.choose (m - x) b * Nat.choose ((n - m) - (m - x)) (k - b)
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [sum_g_aux n m k x a hx]
    have hfact :
        (∑ b ∈ Finset.range (k + 1),
          Nat.choose x a * Nat.choose (m - x) (k - a) * Nat.choose (m - x) b *
            Nat.choose ((n - m) - (m - x)) (k - b))
          =
        ∑ b ∈ Finset.range (k + 1),
          (Nat.choose x a * Nat.choose (m - x) (k - a)) *
            (Nat.choose (m - x) b * Nat.choose ((n - m) - (m - x)) (k - b)) :=
      Finset.sum_congr rfl (fun b _ => by ring)
    rw [hfact, ← Finset.mul_sum]
  · rw [← Finset.sum_mul]
    rw [nat_vandermonde x (m - x) k,
      nat_vandermonde (m - x) ((n - m) - (m - x)) k]
    have h1 : x + (m - x) = m := by omega
    have h2 : (m - x) + ((n - m) - (m - x)) = n - m := by omega
    rw [h1, h2]

/-- Reindex the state-space sum over `ExchangeState m` as a sum over the raw
range `[0, m]`. -/
private theorem exchange_sum_range (n m k x : Nat) :
    ∑ y : ExchangeState m, BernoulliLaplace.transitionNumerator n m k x y.val
      = ∑ y ∈ Finset.range (m + 1), BernoulliLaplace.transitionNumerator n m k x y :=
  Finset.sum_bij (fun (y : ExchangeState m) _ => y.val)
    (fun y _ => Finset.mem_range.mpr y.isLt)
    (fun _ _ _ _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Every feasible row of the exact exchange matrix sums to `1`: the numerators
sum to the denominator (which is nonzero when `k ≤ min m (n - m)`), and the
weights share that denominator. -/
theorem exchangeMatrix_rowStochastic (n m k : Nat) (hk : k ≤ min m (n - m)) :
    ∀ x : ExchangeState m, m - x.val ≤ n - m →
      ∑ y : ExchangeState m, exchangeMatrix n m k x y = 1 := by
  intro x hxseg
  have hxm : x.val ≤ m := by omega
  have hdenom :
      (BernoulliLaplace.transitionDenominator n m k : Rat) ≠ 0 := by
    have h1 : BernoulliLaplace.transitionDenominator n m k ≠ 0 := by
      simp only [BernoulliLaplace.transitionDenominator]
      exact Nat.mul_ne_zero (Nat.choose_ne_zero_iff.mpr (by omega))
        (Nat.choose_ne_zero_iff.mpr (by omega))
    exact_mod_cast h1
  simp only [exchangeMatrix, BernoulliLaplace.transitionWeight]
  rw [← Finset.sum_div, ← Nat.cast_sum, exchange_sum_range,
    exchange_transitionNumerator_sum n m k x.val hxm hxseg]
  exact div_self hdenom

/-! ## Instance certificates: the bridge to the N = 99 literal -/

/-- The hypergeometric target is stationary for the 99/50/25 exchange chain
(instance certificate; the general stationarity theorem is deferred). -/
theorem exchangeTarget_fixed_point_99_50_25 :
    let q := stepExchangeArray 50 (exchangeTable 99 50 25) (exchangeTargetArray 99 50)
    ∀ y : ExchangeState 50, exchangeArrayGet 50 q y = exchangeTarget 99 50 y := by
  native_decide

/-- **Bridge to the pinned N = 99 constant.**  The general exchange-chain TV
after three 25-card exchanges from complete segregation equals `q3`, the
literal already pinned to the Python reference
`fixed_exchange_tv(99, 50, 25, 3)` by
`tests/test_deterministic_fixed_cut.py`. -/
theorem exchangeChainTV_99_50_25_3_eq_q3 : exchangeChainTV 99 50 25 3 = q3 := by
  native_decide

/-! ### Instance certificates for the other headline two-pile rows

Each `exchangeChainTV` scalar below is the exact rational value of
`fixed_exchange_tv` from `experiments/literature_model_checks.py` at the
matching parameters, re-derived by `native_decide` from the Lean array engine
(Lean is authoritative; Python is the independent cross-check).  These are
the exchange-chain legs of the headline two-pile family rows
(N = 52, 99, 100 at ε = 1/100 and 1/1000). -/

/-- N = 99, (50, 49), k = 25, X = 2 — the ε = 1/100 family leg. -/
theorem exchangeChainTV_99_50_25_2_eq :
    exchangeChainTV 99 50 25 2 =
      (12255318415559330995522631403472464258192877 : Rat) /
        4933350368865509640837610315994582805439728012 := by
  native_decide

/-- N = 100, (50, 50), k = 25, X = 2 — same scalar as N = 99 at these
`(m, k, X)` (the `t`-one value is insensitive to whether the lower pile
holds 49 or 50 cards, verified independently of this certificate). -/
theorem exchangeChainTV_100_50_25_2_eq :
    exchangeChainTV 100 50 25 2 =
      (12255318415559330995522631403472464258192877 : Rat) /
        4933350368865509640837610315994582805439728012 := by
  native_decide

/-- N = 52, (8, 44), k = 7, X = 2 — the ε = 1/100 family leg. -/
theorem exchangeChainTV_52_8_7_2_eq :
    exchangeChainTV 52 8 7 2 = (50395704683 : Rat) / 15816640257600 := by
  native_decide

/-- N = 52, (7, 45), k = 6, X = 3 — the ε = 1/1000 family leg. -/
theorem exchangeChainTV_52_7_6_3_eq :
    exchangeChainTV 52 7 6 3 =
      (8295301138016077 : Rat) / 48538085318431233525 := by
  native_decide

/-- N = 100, (50, 50), k = 25, X = 3 — equals `q3`, matching N = 99. -/
theorem exchangeChainTV_100_50_25_3_eq_q3 : exchangeChainTV 100 50 25 3 = q3 := by
  native_decide

/-- The N = 99 / N = 100 ε = 1/100 exchange leg is below threshold. -/
theorem exchangeChainTV_99_50_25_2_lt_one_hundred :
    exchangeChainTV 99 50 25 2 < 1 / 100 := by
  rw [exchangeChainTV_99_50_25_2_eq]
  norm_num

theorem exchangeChainTV_100_50_25_2_lt_one_hundred :
    exchangeChainTV 100 50 25 2 < 1 / 100 := by
  rw [exchangeChainTV_100_50_25_2_eq]
  norm_num

/-- The N = 52 ε = 1/100 exchange leg is below threshold. -/
theorem exchangeChainTV_52_8_7_2_lt_one_hundred :
    exchangeChainTV 52 8 7 2 < 1 / 100 := by
  rw [exchangeChainTV_52_8_7_2_eq]
  norm_num

/-- The N = 52 ε = 1/1000 exchange leg is below threshold. -/
theorem exchangeChainTV_52_7_6_3_lt_one_thousand :
    exchangeChainTV 52 7 6 3 < 1 / 1000 := by
  rw [exchangeChainTV_52_7_6_3_eq]
  norm_num

/-- The N = 100 ε = 1/1000 exchange leg is below threshold. -/
theorem exchangeChainTV_100_50_25_3_lt_one_thousand :
    exchangeChainTV 100 50 25 3 < 1 / 1000 := by
  rw [exchangeChainTV_100_50_25_3_eq_q3]
  norm_num [q3]

end FiniteDeck
end Shufflemath
end