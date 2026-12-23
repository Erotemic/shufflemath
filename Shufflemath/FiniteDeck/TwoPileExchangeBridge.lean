module

public import Shufflemath.FiniteDeck.TwoPileExchange
public import Shufflemath.FiniteDeck.BLDisintegration
public import Shufflemath.BernoulliLaplaceGeneral
public import Shufflemath.Finite
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# Two-pile exchange chain ↔ general BL macro kernel bridge (A3, increment 2a)

Increment 1 (`TwoPileExchange`) built the general two-pile exchange chain as a
materialized array engine over `ExchangeState m = Fin (m + 1)`:
`exchangeChainTV n m k X` is the exact TV after `X` exchanges of `k` cards from
complete segregation, computable by `native_decide`.  The general
Bernoulli–Laplace machinery (`BernoulliLaplaceGeneral`) runs the same chain as
a `Dist`-level kernel `blExchangeKernel` on the admissible macrostate space
`BLState n m m`, with hypergeometric stationary law `blStationaryDist`; and the
deck-level disintegration headline (G2.13,
`two_physical_perfect_exchanges_uniform_deck`) bounds the deck TV of `X`
perfect physical exchange steps by exactly the TV of
`run (blExchangeKernel p) X (pointMass x0)` against `blStationaryDist p`.

This module closes that loop.  The array-engine TV equals the `Dist`-level TV:

* `exchangeChainTV n m k X
    = Dist.tv (run (blExchangeKernel (exchangeAdm n m k ...)) X
        (pointMass (segState n m ...)))
        (blStationaryDist (exchangeAdm n m k ...))`,

via four ingredients:

1. **Pointwise identities.**  The general transition weight at `r = m` is
   definitionally the three-argument `BernoulliLaplace.transitionWeight`, and
   `blStationary n m m` is definitionally `exchangeTarget n m`
   (`transitionWeight_gen_eq_3arg`, `blStationary_eq_exchangeTarget`).
2. **Feasible-window closure.**  From a feasible macrostate `x`
   (`x ≤ m`, `m - x ≤ n - m`) the exchange kernel only reaches feasible
   targets `y ≥ 2m - n`: the returning count `b = y - (x - a)` is forced
   `k - b > (n - m) - (m - x)`, so the right-pile factor
   `C((n - m) - (m - x), k - b)` vanishes (`transitionNumerator_below_window`,
   `exchangeMatrix_below_window`).
3. **Arrayification compatibility.**  `blLawToArray`-style pointwise mass
   representation: for any array `p` whose entries are the masses of a
   `BLState`-level law `μ` (zero outside the feasible window), one array step
   agrees with `apply · K` and the `X`-step array run agrees with
   `run K X μ` (`stepExchangeArray_mass_rep`, `runExchangeArray_mass_rep`).
4. **TV transport** across the feasible-window/`BLState` bijection
   (`exchangeChainTV_eq_tv_run`).

With this bridge the A3 family telescope (increment 2b) can price the ideal
leg of every headline two-pile family by `exchangeChainTV`, which
`native_decide` evaluates and which is pinned to the Python reference
`fixed_exchange_tv` at the headline instances.
-/

open Finset
open BernoulliLaplaceGeneral

/-- The two-pile exchange admissibility data at `r = m`: deck `n` split into
piles `m` / `n - m`, "special" cards = original-left cards, exchanging `k`
cards between the piles. -/
def exchangeAdm (n m k : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) : BernoulliLaplaceGeneral.ExchangeAdmissible where
  N := n
  m := m
  r := m
  k := k
  h0m := hm
  hmn := hmn
  hrN := Nat.le_of_lt hmn
  hk0 := hk0
  hkm := by omega
  hknm := by omega

@[simp]
theorem exchangeAdm_N (n m k : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) : (exchangeAdm n m k hm hmn hk0 hk).N = n := rfl

@[simp]
theorem exchangeAdm_m (n m k : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) : (exchangeAdm n m k hm hmn hk0 hk).m = m := rfl

@[simp]
theorem exchangeAdm_r (n m k : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) : (exchangeAdm n m k hm hmn hk0 hk).r = m := rfl

@[simp]
theorem exchangeAdm_k (n m k : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) : (exchangeAdm n m k hm hmn hk0 hk).k = k := rfl

/-- The segregated start macrostate: all `m` special cards in the left pile. -/
def segState (n m : Nat) (_hmn : m < n) :
    BernoulliLaplaceGeneral.BLState n m m :=
  ⟨m, by simp only [blLo, blHi]; constructor <;> omega⟩

theorem segState_val (n m : Nat) (hmn : m < n) :
    (segState n m hmn).val = m := rfl

/-- A feasible `ExchangeState m` viewed as a `BLState n m m` macrostate.
Feasibility (`m - x.val ≤ n - m`) is exactly the lower window bound
`blLo n m m ≤ x.val` once `blLo`/`blHi` are unfolded. -/
def blStateOf (n m : Nat) (x : ExchangeState m) (hfx : m - x.val ≤ n - m) :
    BernoulliLaplaceGeneral.BLState n m m :=
  ⟨x.val, by
    simp only [blLo, blHi]
    have := x.isLt
    omega⟩

theorem blStateOf_val (n m : Nat) (x : ExchangeState m) (hfx : m - x.val ≤ n - m) :
    (blStateOf n m x hfx).val = x.val := rfl

/-! ## Pointwise identities between the two chain representations -/

/-- The general transition weight at `r = m` is definitionally the
three-argument `BernoulliLaplace.transitionWeight` used by the array engine. -/
theorem transitionWeight_gen_eq_3arg (n m k x y : Nat) :
    BernoulliLaplaceGeneral.transitionWeight n m m k x y =
      BernoulliLaplace.transitionWeight n m k x y :=
  rfl

/-- The general stationary mass at `r = m` is the array engine's
hypergeometric target. -/
theorem blStationary_eq_exchangeTarget (n m : Nat)
    (x : BernoulliLaplaceGeneral.BLState n m m) :
    BernoulliLaplaceGeneral.blStationary n m m x =
      exchangeTarget n m ⟨x.val, Nat.lt_succ_of_le (Nat.le_trans x.2.2 (Nat.min_le_left m m))⟩ :=
  rfl

/-! ## Feasible-window closure -/

/-- **Window closure (scalar form).**  From a feasible macrostate `x`
(`x ≤ m`, `m - x ≤ n - m`) the exchange kernel only puts mass on feasible
targets: if `y < m - (n - m)` then every microscopic exchange term's returning
count `b = y - (x - a)` satisfies `k - b > (n - m) - (m - x)`, so the
right-pile factor `C((n - m) - (m - x), k - b)` vanishes. -/
theorem transitionNumerator_below_window (n m k x y : Nat)
    (hxm : x ≤ m) (hxseg : m - x ≤ n - m) (hy : y < m - (n - m)) :
    BernoulliLaplace.transitionNumerator n m k x y = 0 := by
  have hterm : ∀ a ∈ Finset.range (k + 1),
      (if x - a ≤ y then
        if y - (x - a) ≤ k then
          Nat.choose x a * Nat.choose (m - x) (k - a) *
            Nat.choose (m - x) (y - (x - a)) *
            Nat.choose ((n - m) - (m - x)) (k - (y - (x - a)))
        else
          0
       else
         0) = 0 := by
    intro a ha
    simp only [Finset.mem_range] at ha
    have hak : a ≤ k := Nat.le_of_lt_succ ha
    split_ifs with h1 h2
    · have h4 : (n - m) - (m - x) < k - (y - (x - a)) := by omega
      rw [Nat.choose_eq_zero_of_lt h4]
      ring
    · rfl
    · rfl
  simp only [BernoulliLaplace.transitionNumerator]
  exact Finset.sum_eq_zero hterm

/-- **Window closure (matrix form).**  A feasible row only reaches feasible
columns: `exchangeMatrix n m k x y = 0` whenever `x` is feasible
(`m - x.val ≤ n - m`) and `y` is below the window (`y.val < m - (n - m)`). -/
theorem exchangeMatrix_below_window (n m k : Nat) (x y : ExchangeState m)
    (hfx : m - x.val ≤ n - m) (hy : y.val < m - (n - m)) :
    exchangeMatrix n m k x y = 0 := by
  have hxm : x.val ≤ m := Nat.le_of_lt_succ x.isLt
  simp [exchangeMatrix, BernoulliLaplace.transitionWeight,
    transitionNumerator_below_window n m k x.val y.val hxm hfx hy]

/-! ## Kernel/matrix entry identity -/

/-- The array-engine matrix entry is exactly the mass of the `Dist`-level
exchange-kernel row, for feasible source and target states. -/
theorem exchangeMatrix_eq_mass_kernel (n m k : Nat) (hm : 0 < m) (hmn : m < n)
    (hk0 : 0 < k) (hk : k ≤ min m (n - m)) (x y : ExchangeState m)
    (hfx : m - x.val ≤ n - m) (hfy : m - y.val ≤ n - m) :
    exchangeMatrix n m k x y =
      Dist.mass (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk) (blStateOf n m x hfx))
        (blStateOf n m y hfy) :=
  rfl

/-! ## Table getElem normalization -/

/-- Reading an `ofFn`-materialized vector at the canonical index. -/
theorem exchangeArrayGet_ofFn (m : Nat) (f : ExchangeState m → Rat)
    (i : ExchangeState m) :
    exchangeArrayGet m (Array.ofFn f) i = f i := by
  simp [exchangeArrayGet, i.isLt]

@[simp]
theorem exchangeTable_getElem (n m k : Nat) (x y : ExchangeState m) :
    ((exchangeTable n m k)[x.val]!)[y.val]! = exchangeMatrix n m k x y := by
  simp [exchangeTable, x.isLt, y.isLt]

/-! ## Arrayification compatibility: one step and the whole run -/

/-- **One array step agrees with `apply · K` on the window.**  For any array
`p` whose entries are the masses of a `BLState`-level law `μ` on the feasible
window (zero outside it), one materialized step read at a feasible `y` equals
the mass of `apply μ K` at `y`. -/
private theorem stepExchangeArray_mass_pos (n m k : Nat)
    (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k) (hk : k ≤ min m (n - m))
    (μ : Dist (BernoulliLaplaceGeneral.BLState n m m)) (p : ExchangeArray)
    (hpos : ∀ (x : ExchangeState m) (hfeas : m - x.val ≤ n - m),
      exchangeArrayGet m p x = Dist.mass μ (blStateOf n m x hfeas))
    (hzero : ∀ (x : ExchangeState m), ¬ (m - x.val ≤ n - m) →
      exchangeArrayGet m p x = 0)
    (y : ExchangeState m) (hfy : m - y.val ≤ n - m) :
    exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) y =
      Dist.mass (FiniteKernel.apply μ
        (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk))) (blStateOf n m y hfy) := by
  -- Expand the materialized step as a weighted sum over all states.
  have hsum : exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) y
      = ∑ x : ExchangeState m, exchangeArrayGet m p x * exchangeMatrix n m k x y := by
    simp only [stepExchangeArray, exchangeArrayGet_ofFn, exchangeTable_getElem]
  rw [hsum]
  -- Infeasible sources carry zero mass, so the sum localizes to the window.
  have hloc : ∑ x : ExchangeState m, exchangeArrayGet m p x * exchangeMatrix n m k x y
      = ∑ x ∈ Finset.univ.filter (fun x : ExchangeState m => m - x.val ≤ n - m),
          exchangeArrayGet m p x * exchangeMatrix n m k x y := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x _ hinf
    have hnf : ¬ (m - x.val ≤ n - m) := fun hfeas =>
      hinf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas⟩)
    rw [hzero x hnf]
    ring
  rw [hloc]
  -- Transport across the feasible-window/`BLState` bijection.
  have hbij : ∑ x ∈ Finset.univ.filter (fun x : ExchangeState m => m - x.val ≤ n - m),
      exchangeArrayGet m p x * exchangeMatrix n m k x y
      = ∑ z : BernoulliLaplaceGeneral.BLState n m m,
          Dist.mass μ z *
            Dist.mass (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk) z)
              (blStateOf n m y hfy) := by
    apply Finset.sum_bij (fun (x : ExchangeState m) (hx : _) =>
      blStateOf n m x (Finset.mem_filter.mp hx).2)
    · intro x _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h12
      exact Fin.ext
        (congrArg (fun w : BernoulliLaplaceGeneral.BLState n m m => w.val) h12)
    · intro z _
      have hlo : m - z.val ≤ n - m := by
        have h1 := z.2.1
        simp only [blLo] at h1
        omega
      have hhi : z.val < m + 1 := by
        have h2 := z.2.2
        simp only [blHi] at h2
        omega
      exact ⟨⟨z.val, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩, rfl⟩
    · intro x hx
      have hfx : m - x.val ≤ n - m := (Finset.mem_filter.mp hx).2
      rw [hpos x hfx, exchangeMatrix_eq_mass_kernel n m k hm hmn hk0 hk x y hfx hfy]
  rw [hbij]
  exact (FiniteKernel.apply_mass μ
    (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) (blStateOf n m y hfy)).symm

/-- **One array step is zero outside the window** (infeasible targets). -/
private theorem stepExchangeArray_mass_zero (n m k : Nat)
    (_hm : 0 < m) (hmn : m < n) (_hk0 : 0 < k) (_hk : k ≤ min m (n - m))
    (_μ : Dist (BernoulliLaplaceGeneral.BLState n m m)) (p : ExchangeArray)
    (hzero : ∀ (x : ExchangeState m), ¬ (m - x.val ≤ n - m) →
      exchangeArrayGet m p x = 0)
    (y : ExchangeState m) (hinf : ¬ (m - y.val ≤ n - m)) :
    exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) y = 0 := by
  have hy' : y.val < m - (n - m) := by omega
  have hsum : exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) y
      = ∑ x : ExchangeState m, exchangeArrayGet m p x * exchangeMatrix n m k x y := by
    simp only [stepExchangeArray, exchangeArrayGet_ofFn, exchangeTable_getElem]
  rw [hsum]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hfx : m - x.val ≤ n - m
  · rw [exchangeMatrix_below_window n m k x y hfx hy']
    ring
  · rw [hzero x hfx]
    ring

/-- **The `X`-step array run agrees with `run K X μ`.**  Generalized over the
initial array and the starting law (matching the array implementation's
`runExchangeArray t P (step p T)` recursion), exactly as
`runCommanderArray_eq_run`. -/
private theorem runExchangeArray_mass_rep (n m k : Nat)
    (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k) (hk : k ≤ min m (n - m)) :
    ∀ (X : Nat) (p : ExchangeArray)
      (μ : Dist (BernoulliLaplaceGeneral.BLState n m m)),
      (∀ (x : ExchangeState m) (hfeas : m - x.val ≤ n - m),
        exchangeArrayGet m p x = Dist.mass μ (blStateOf n m x hfeas)) →
      (∀ (x : ExchangeState m), ¬ (m - x.val ≤ n - m) →
        exchangeArrayGet m p x = 0) →
      (∀ (i : ExchangeState m) (hfeas : m - i.val ≤ n - m),
        exchangeArrayGet m (runExchangeArray m X (exchangeTable n m k) p) i =
          Dist.mass (FiniteKernel.run
            (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) X μ)
            (blStateOf n m i hfeas)) ∧
      (∀ (i : ExchangeState m), ¬ (m - i.val ≤ n - m) →
        exchangeArrayGet m (runExchangeArray m X (exchangeTable n m k) p) i = 0) := by
  intro X
  induction X with
  | zero =>
    intro p μ hpos hzero
    -- `runExchangeArray m 0 T p = p` and `run K 0 μ = μ` are definitional.
    exact ⟨hpos, hzero⟩
  | succ X ih =>
    intro p μ hpos hzero
    have hsp : ∀ (x : ExchangeState m) (hfeas : m - x.val ≤ n - m),
        exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) x =
          Dist.mass (FiniteKernel.apply μ
            (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)))
            (blStateOf n m x hfeas) :=
      stepExchangeArray_mass_pos n m k hm hmn hk0 hk μ p hpos hzero
    have hsz : ∀ (x : ExchangeState m), ¬ (m - x.val ≤ n - m) →
        exchangeArrayGet m (stepExchangeArray m (exchangeTable n m k) p) x = 0 :=
      stepExchangeArray_mass_zero n m k hm hmn hk0 hk μ p hzero
    have ih' := ih
      (stepExchangeArray m (exchangeTable n m k) p)
      (FiniteKernel.apply μ (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)))
      hsp hsz
    constructor
    · intro i hfeas
      change exchangeArrayGet m
          (runExchangeArray m X (exchangeTable n m k)
            (stepExchangeArray m (exchangeTable n m k) p)) i =
        Dist.mass (FiniteKernel.run
          (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) X
          (FiniteKernel.apply μ
            (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk))))
          (blStateOf n m i hfeas)
      exact ih'.1 i hfeas
    · intro i hinf
      change exchangeArrayGet m
          (runExchangeArray m X (exchangeTable n m k)
            (stepExchangeArray m (exchangeTable n m k) p)) i = 0
      exact ih'.2 i hinf

/-- The segregated initial array puts mass `1` on the segregated state when
read inside the feasible window. -/
theorem exchangeInitialArray_mass_pos (n m : Nat) (hmn : m < n)
    (x : ExchangeState m) (hfeas : m - x.val ≤ n - m) :
    exchangeArrayGet m (exchangeInitialArray m) x =
      Dist.mass (Dist.pointMass (segState n m hmn)) (blStateOf n m x hfeas) := by
  by_cases hxm : x.val = m
  · -- `x.val = m`: both sides are `1`.
    have h1 : exchangeArrayGet m (exchangeInitialArray m) x = 1 := by
      simp [exchangeInitialArray, exchangeArrayGet_ofFn, exchangeInitial, hxm]
    have h2 : Dist.mass (Dist.pointMass (segState n m hmn)) (blStateOf n m x hfeas) = 1 := by
      rw [Dist.mass_pointMass]
      have hsub : blStateOf n m x hfeas = segState n m hmn := Subtype.ext hxm
      rw [hsub]
      simp
    exact h1.trans h2.symm
  · -- `x.val ≠ m` (but feasible): both sides are `0`.
    have h1 : exchangeArrayGet m (exchangeInitialArray m) x = 0 := by
      simp [exchangeInitialArray, exchangeArrayGet_ofFn, exchangeInitial, hxm]
    have h2 : Dist.mass (Dist.pointMass (segState n m hmn)) (blStateOf n m x hfeas) = 0 := by
      rw [Dist.mass_pointMass]
      have hne : blStateOf n m x hfeas ≠ segState n m hmn := by
        intro h
        have hv := congrArg (fun w : BernoulliLaplaceGeneral.BLState n m m => w.val) h
        exact hxm hv
      simp [hne]
    exact h1.trans h2.symm

/-- The segregated initial array is zero outside the feasible window. -/
theorem exchangeInitialArray_mass_zero (n m : Nat) (hmn : m < n)
    (x : ExchangeState m) (hinf : ¬ (m - x.val ≤ n - m)) :
    exchangeArrayGet m (exchangeInitialArray m) x = 0 := by
  have hxm : x.val ≠ m := by omega
  simp [exchangeInitialArray, exchangeArrayGet_ofFn, exchangeInitial, hxm]

/-- The `X`-step array run from complete segregation, read inside the feasible
window, is the semantic `run` law from the segregated start. -/
theorem exchangeRun_mass_pos (n m k X : Nat) (hm : 0 < m) (hmn : m < n)
    (hk0 : 0 < k) (hk : k ≤ min m (n - m)) (i : ExchangeState m)
    (hfeas : m - i.val ≤ n - m) :
    exchangeArrayGet m (exchangeRun n m k X) i =
      Dist.mass (FiniteKernel.run
        (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) X
        (Dist.pointMass (segState n m hmn))) (blStateOf n m i hfeas) := by
  have hrep := runExchangeArray_mass_rep n m k hm hmn hk0 hk X
    (exchangeInitialArray m) (Dist.pointMass (segState n m hmn))
    (exchangeInitialArray_mass_pos n m hmn) (exchangeInitialArray_mass_zero n m hmn)
  simp only [exchangeRun]
  exact hrep.1 i hfeas

/-- The `X`-step array run from complete segregation is zero outside the
feasible window. -/
theorem exchangeRun_mass_zero (n m k X : Nat) (hm : 0 < m) (hmn : m < n)
    (hk0 : 0 < k) (hk : k ≤ min m (n - m)) (i : ExchangeState m)
    (hinf : ¬ (m - i.val ≤ n - m)) :
    exchangeArrayGet m (exchangeRun n m k X) i = 0 := by
  have hrep := runExchangeArray_mass_rep n m k hm hmn hk0 hk X
    (exchangeInitialArray m) (Dist.pointMass (segState n m hmn))
    (exchangeInitialArray_mass_pos n m hmn) (exchangeInitialArray_mass_zero n m hmn)
  simp only [exchangeRun]
  exact hrep.2 i hinf

/-! ## TV transport across the window bijection -/

/-- The hypergeometric target vanishes outside the feasible window:
`m - x.val > n - m` forces `C(n - m, m - x.val) = 0`. -/
theorem exchangeTarget_zero_outside (n m : Nat) (x : ExchangeState m)
    (hinf : ¬ (m - x.val ≤ n - m)) : exchangeTarget n m x = 0 := by
  simp only [exchangeTarget]
  have h0 : Nat.choose (n - m) (m - x.val) = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [h0]

/-- **The array-engine TV equals the `Dist`-level TV.**  This is the bridge
that lets the A3 family telescope price the ideal leg of every headline
two-pile family by `exchangeChainTV`. -/
theorem exchangeChainTV_eq_tv_run (n m k X : Nat) (hm : 0 < m) (hmn : m < n)
    (hk0 : 0 < k) (hk : k ≤ min m (n - m)) :
    exchangeChainTV n m k X =
      Dist.tv (FiniteKernel.run
          (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) X
          (Dist.pointMass (segState n m hmn)))
        (blStationaryDist (exchangeAdm n m k hm hmn hk0 hk)) := by
  -- The target vanishes outside the window, and the array run does too, so
  -- the whole sum localizes to the feasible window.
  have hL : ∑ x : ExchangeState m,
      |exchangeArrayGet m (exchangeRun n m k X) x - exchangeTarget n m x|
      = ∑ x ∈ Finset.univ.filter (fun x : ExchangeState m => m - x.val ≤ n - m),
          |exchangeArrayGet m (exchangeRun n m k X) x - exchangeTarget n m x| := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x _ hinf
    have hnf : ¬ (m - x.val ≤ n - m) :=
      fun hfeas => hinf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfeas⟩)
    rw [exchangeRun_mass_zero n m k X hm hmn hk0 hk x hnf,
      exchangeTarget_zero_outside n m x hnf]
    simp
  have hR : ∑ x ∈ Finset.univ.filter (fun x : ExchangeState m => m - x.val ≤ n - m),
      |exchangeArrayGet m (exchangeRun n m k X) x - exchangeTarget n m x|
      = ∑ z : BernoulliLaplaceGeneral.BLState n m m,
          |Dist.mass (FiniteKernel.run
              (blExchangeKernel (exchangeAdm n m k hm hmn hk0 hk)) X
              (Dist.pointMass (segState n m hmn))) z
            - Dist.mass (blStationaryDist (exchangeAdm n m k hm hmn hk0 hk)) z| := by
    apply Finset.sum_bij (fun (x : ExchangeState m) (hx : _) =>
      blStateOf n m x (Finset.mem_filter.mp hx).2)
    · intro x _
      exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h12
      exact Fin.ext
        (congrArg (fun w : BernoulliLaplaceGeneral.BLState n m m => w.val) h12)
    · intro z _
      have hlo : m - z.val ≤ n - m := by
        have h1 := z.2.1
        simp only [blLo] at h1
        omega
      have hhi : z.val < m + 1 := by
        have h2 := z.2.2
        simp only [blHi] at h2
        omega
      exact ⟨⟨z.val, hhi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlo⟩, rfl⟩
    · intro x hx
      have hfx : m - x.val ≤ n - m := (Finset.mem_filter.mp hx).2
      simp only [exchangeRun_mass_pos n m k X hm hmn hk0 hk x hfx]
      rfl
  simp only [exchangeChainTV, exchangeArrayAsVector, Dist.tv, vectorTV]
  rw [hL, hR]
  rfl

/-! ## Deferred increment-1 item: the target is a distribution -/

/-- **The hypergeometric target sums to `1`** (Vandermonde): the deferred
`exchangeTarget_sum` from increment 1. -/
theorem exchangeTarget_sum (n m : Nat) (hmn : m ≤ n) :
    ∑ x : ExchangeState m, exchangeTarget n m x = 1 := by
  have hv : ∑ x : ExchangeState m,
      (Nat.choose m x.val * Nat.choose (n - m) (m - x.val) : Nat)
      = Nat.choose n m := by
    have hv' := nat_vandermonde m (n - m) m
    have hsum : m + (n - m) = n := by omega
    rw [hsum] at hv'
    have hbij : ∑ x : ExchangeState m,
        (Nat.choose m x.val * Nat.choose (n - m) (m - x.val) : Nat)
        = ∑ i ∈ Finset.range (m + 1),
            Nat.choose m i * Nat.choose (n - m) (m - i) :=
      Finset.sum_bij (fun (x : ExchangeState m) _ => x.val)
        (fun x _ => Finset.mem_range.mpr x.isLt)
        (fun _ _ _ _ h => Fin.ext h)
        (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    exact hbij.trans hv'
  simp only [exchangeTarget]
  rw [← Finset.sum_div, ← Nat.cast_sum, hv]
  exact div_self (by exact_mod_cast (Nat.choose_ne_zero_iff.mpr hmn))

/-! ## Instance export -/

/-- The bridge at the N = 99 headline: the `Dist`-level three-exchange TV from
the segregated start equals the pinned literal `q3`. -/
theorem tv_run_blExchangeKernel_99_50_25_3_eq_q3 :
    Dist.tv (FiniteKernel.run
        (blExchangeKernel (exchangeAdm 99 50 25 (by omega) (by omega) (by omega) (by omega))) 3
        (Dist.pointMass (segState 99 50 (by omega))))
        (blStationaryDist (exchangeAdm 99 50 25 (by omega) (by omega) (by omega) (by omega)))
      = q3 := by
  rw [← exchangeChainTV_eq_tv_run 99 50 25 3 (by omega) (by omega) (by omega) (by omega)]
  exact exchangeChainTV_99_50_25_3_eq_q3

/-! ## The deck-level face: the general `(n, m, k, X)` exchange-chain theorem -/

/-- **The general two-pile exchange-chain theorem (deck level).**  For the
two-pile family parameters `(n, m, k)` with complete segregation start, the
deck-level physical exchange chain — `X` perfect physical `k`-exchanges
(`rawExchange`) interleaved with perfect-local pile resampling
(`exchangeThenLocalReset`) — run from the lifted segregated macrostate and
compared to the **uniform distribution on the whole deck**, has total
variation exactly the array-engine scalar `exchangeChainTV n m k X`.

This is the deck-level face of the general `(n, m, k, X)` theorem promised by
the A3 certification: it composes the generic G2.13 deck-uniform headline
(`two_physical_perfect_exchanges_uniform_deck`) with the array↔`Dist` bridge
`exchangeChainTV_eq_tv_run`.  With the `native_decide` instance exports of
`exchangeChainTV`, the exchange-chain TV leg of every headline two-pile row
is machine-checked at the deck level. -/
theorem two_pile_physical_exchange_chain_tv_eq_exchangeChainTV
    (n m k X : Nat) (hm : 0 < m) (hmn : m < n) (hk0 : 0 < k)
    (hk : k ≤ min m (n - m)) :
    Dist.tv
      (FiniteKernel.run
        (PhysicalExchangeReduction.exchangeThenLocalReset
          (membership n m (Nat.le_of_lt hmn))
          (localLift n m (Nat.le_of_lt hmn))
          (rawExchange (exchangeAdm n m k hm hmn hk0 hk)))
        X
        (FiniteKernel.apply (Dist.pointMass (segState n m hmn))
          (FiniteKernel.comp
            (uniformCountFiberMembership (exchangeAdm n m k hm hmn hk0 hk))
            (localLift n m (Nat.le_of_lt hmn)))))
      (GSR.uniformDist (Deck n))
    = exchangeChainTV n m k X := by
  have h1 := two_physical_perfect_exchanges_uniform_deck
    (exchangeAdm n m k hm hmn hk0 hk) (segState n m hmn) X
  have h2 := exchangeChainTV_eq_tv_run n m k X hm hmn hk0 hk
  exact h1.trans h2.symm

end FiniteDeck
end Shufflemath
end