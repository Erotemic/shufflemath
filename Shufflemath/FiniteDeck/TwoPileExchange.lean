module

public import Shufflemath.BernoulliLaplace
public meta import Shufflemath.BernoulliLaplace
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Field
public meta import Shufflemath.TotalVariation

-- Only what the results use; the full file is `Earlier/FiniteDeck/TwoPileExchange.lean`.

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

end FiniteDeck
end Shufflemath
end
