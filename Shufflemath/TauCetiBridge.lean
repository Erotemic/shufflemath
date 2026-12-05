module

public import Shufflemath.Finite
public import Shufflemath.TotalVariation
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.Kernel.Invariance
public import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Tau Ceti interoperability bridge

This module is the production interoperability layer between Shufflemath's
exact finite probability representations (`Shufflemath.Dist`,
`Shufflemath.FiniteKernel`) and Tau Ceti's measure-theoretic probability
kernels (`ProbabilityTheory.Kernel`, Mathlib `PMF`).

Every conversion connects the actual production definitions:

* `toPMF` reads the exact rational mass function `Dist.mass` (the `StdSimplex`
  weights) and casts it to `ℝ≥0∞`; normalization is exactly `Dist.sum_mass`,
  so no executable computation is replaced or approximated.
* `toMeasure` is the Mathlib measure underlying `toPMF`.
* `toKernel` is the Tau Ceti kernel `Kernel.ofPMF` whose row at `x` is the
  measure of the exact distribution `K x` (see `toKernel_apply`).

The preservation properties required by the repository completion contract are
proved here:

* singleton probability masses (`toMeasure_real_singleton`,
  `toKernel_real_singleton`),
* normalization (`toMeasure_univ`),
* deterministic kernels and point masses (`toPMF_pointMass`,
  `toKernel_deterministic`, `toKernel_identity`),
* application of kernels to distributions (`toPMF_bind`, `toMeasure_apply`),
* kernel composition with the correct orientation (`toKernel_comp`,
  `toKernel_compPow`),
* pushforward and multi-step observation (`toMeasure_map_deterministic`,
  `toMeasure_run`),
* stationarity and detailed balance in exact rational form
  (`isInvariant_toKernel_iff`, `isReversible_toKernel_iff`),
* total variation distance, accounting explicitly for the normalization
  conventions (`dist_tv_eq_tvDist_div_two`: Shufflemath's `Dist.tv` uses the
  `1/2 · Σ` convention over exact rationals; Mathlib/Tau Ceti `tvDist` is the
  full ℓ¹ distance, so the two differ by a factor of two).

The exact rational representation remains the executable source of truth; the
analytical representation complements it.

Implementation note: Tau Ceti's `Kernel.ofPMF` is not `@[expose]`d upstream,
so its definition cannot be delta-unfolded from this module; every use goes
through the exposed equation `Kernel.ofPMF_apply` (see `toKernel_apply`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Shufflemath

/-!
## Discrete measurable structures on production state spaces

Mathlib provides discrete measurable-space instances for `Fin n`, `ℕ`, `ℤ`,
`ℚ`, and `Bool` (`Mathlib.MeasureTheory.MeasurableSpace.Instances`), induced
instances for subtypes (`Mathlib.MeasureTheory.MeasurableSpace.Constructions`,
so e.g. `BernoulliLaplaceGeneral.BLState` inherits one), and singleton-class
instances for all of the above. The deck type
`FiniteDeck.Deck N = Equiv.Perm (Fin N)` has no Mathlib measurable-space
instance, so it is given the canonical discrete σ-algebra here.
-/

instance instMeasurableSpaceDeckPerm (N : Nat) : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤

instance instMeasurableSingletonClassDeckPerm (N : Nat) :
    MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ => trivial⟩

namespace TauCetiBridge

variable {α β γ : Type*}

/-! ### Real/ENNReal cast helpers -/

section CastHelpers

private theorem abs_ratCast (q : Rat) : |(q : ℝ)| = ((|q| : Rat) : ℝ) := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg (by exact_mod_cast hq), abs_of_nonneg hq]
  · rw [abs_of_nonpos (by exact_mod_cast hq), abs_of_nonpos hq, Rat.cast_neg]

private theorem ofReal_inj_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ENNReal.ofReal p = ENNReal.ofReal q ↔ p = q :=
  ⟨fun h => by rw [← ENNReal.toReal_ofReal hp, ← ENNReal.toReal_ofReal hq, h],
   fun h => by rw [h]⟩

private theorem ofReal_finset_sum_mul {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ENNReal.ofReal (∑ i ∈ s, a i * b i) =
      ∑ i ∈ s, ENNReal.ofReal (a i) * ENNReal.ofReal (b i) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)]
  exact Finset.sum_congr rfl fun i hi => ENNReal.ofReal_mul (ha i hi)

end CastHelpers

/-! ### Exact distributions as PMFs and measures -/

/-- The exact rational distribution `mu` viewed as a probability mass function:
the pointwise mass, cast to `ℝ≥0∞`. Normalization is exactly `Dist.sum_mass`. -/
noncomputable def toPMF [Fintype α] (mu : Dist α) : PMF α :=
  PMF.ofFintype (fun x => ENNReal.ofReal (Dist.mass mu x : ℝ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => by exact_mod_cast Dist.mass_nonneg mu x,
      show (∑ x : α, (Dist.mass mu x : ℝ)) = 1 from by
        rw [← Rat.cast_sum, Dist.sum_mass, Rat.cast_one],
      ENNReal.ofReal_one]

@[simp] theorem toPMF_apply [Fintype α] (mu : Dist α) (x : α) :
    toPMF mu x = ENNReal.ofReal (Dist.mass mu x : ℝ) := rfl

/-- The exact distribution viewed as a Mathlib measure. -/
noncomputable def toMeasure [Fintype α] [MeasurableSpace α] (mu : Dist α) : Measure α :=
  (toPMF mu).toMeasure

/-- Normalization: the measure underlying an exact distribution has total mass `1`. -/
theorem toMeasure_univ [Fintype α] [MeasurableSpace α] (mu : Dist α) :
    (toMeasure mu) Set.univ = 1 := by
  show (toPMF mu).toMeasure Set.univ = 1
  exact measure_univ

/-- The measure underlying an exact distribution is a probability measure (hence finite).
This instance is stated at the level of the bridge `toMeasure` so that the
`IsProbabilityMeasure → IsZeroOrProbabilityMeasure → IsFiniteMeasure` chain applies. -/
instance [Fintype α] [MeasurableSpace α] (mu : Dist α) :
    IsProbabilityMeasure (toMeasure mu) :=
  ⟨by show (toPMF mu).toMeasure Set.univ = 1; exact measure_univ⟩

/-- Singleton probability masses: the real mass of `{x}` under `toMeasure mu` is the exact
rational mass of `x` in `mu`. -/
theorem toMeasure_real_singleton [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (mu : Dist α) (x : α) :
    (toMeasure mu).real {x} = (Dist.mass mu x : ℝ) := by
  show ((toPMF mu).toMeasure {x}).toReal = _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), toPMF_apply,
    ENNReal.toReal_ofReal]
  exact_mod_cast Dist.mass_nonneg mu x

/-! ### Exact finite kernels as Markov kernels -/

/-- The exact finite kernel `K` viewed as a Tau Ceti Markov kernel: the row at `x` is the
measure underlying the exact distribution `K x`. -/
noncomputable def toKernel [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (K : FiniteKernel α β) : Kernel α β :=
  Kernel.ofPMF (fun x => toPMF (K x))

/-- The row of `toKernel K` at `x` is exactly the measure `toMeasure (K x)`. Proved through
the exposed equation `Kernel.ofPMF_apply` (the definition of `Kernel.ofPMF` itself is not
exposed upstream and cannot be delta-unfolded from this module). -/
theorem toKernel_apply [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (K : FiniteKernel α β) (x : α) :
    toKernel K x = toMeasure (K x) := by
  show (Kernel.ofPMF (fun x => toPMF (K x))) x = toMeasure (K x)
  rw [Kernel.ofPMF_apply]
  rfl

/-- Singleton transition masses: the real mass of `{y}` under the `x`-row of `toKernel K`
is the exact rational transition mass `(K x) y`. -/
theorem toKernel_real_singleton [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (K : FiniteKernel α β) (x : α) (y : β) :
    (toKernel K x).real {y} = (Dist.mass (K x) y : ℝ) := by
  rw [toKernel_apply]
  exact toMeasure_real_singleton (K x) y

/-- The exact point mass as a PMF: `toPMF (Dist.pointMass x) = PMF.pure x`. -/
theorem toPMF_pointMass [Fintype α] [DecidableEq α] (x : α) :
    toPMF (Dist.pointMass x) = PMF.pure x := by
  refine PMF.ext fun y => ?_
  rw [toPMF_apply, Dist.mass_pointMass, PMF.pure_apply]
  split
  · simp only [Rat.cast_one, ENNReal.ofReal_one]
  · simp only [Rat.cast_zero, ENNReal.ofReal_zero]

/-- Deterministic exact kernels become deterministic Markov kernels. -/
theorem toKernel_deterministic [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [DecidableEq β] (f : α → β) :
    toKernel (FiniteKernel.deterministic f) =
      Kernel.deterministic f (measurable_of_countable f) := by
  have hrow (x : α) : toPMF (FiniteKernel.deterministic f x) = PMF.pure (f x) := by
    show toPMF (Dist.pointMass (f x)) = PMF.pure (f x)
    exact toPMF_pointMass (f x)
  refine Kernel.ext fun x => ?_
  rw [toKernel_apply]
  show ((toPMF (FiniteKernel.deterministic f x)).toMeasure) =
    Kernel.deterministic f (measurable_of_countable f) x
  rw [hrow, PMF.toMeasure_pure, Kernel.deterministic_apply]

/-- The identity exact kernel becomes `Kernel.id`. -/
theorem toKernel_identity [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] :
    toKernel (FiniteKernel.identity : FiniteKernel α α) = Kernel.id := by
  have hid : (FiniteKernel.identity : FiniteKernel α α) =
      FiniteKernel.deterministic (id : α → α) := rfl
  have hd := toKernel_deterministic (id : α → α)
  rw [hid, hd]
  refine Kernel.ext fun x => ?_
  rw [Kernel.deterministic_apply, Kernel.id_apply]
  rfl

/-! ### Application of kernels to distributions -/

/-- The exact pushforward mass as an ENNReal sum of products of exact masses. -/
private theorem ofReal_apply_mass_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (mu : Dist α) (K : FiniteKernel α β) (x : β) :
    ENNReal.ofReal (↑(Dist.mass (FiniteKernel.apply mu K) x) : ℝ) =
      ∑ j, ENNReal.ofReal (↑(Dist.mass mu j) : ℝ) *
        ENNReal.ofReal (↑(Dist.mass (K j) x) : ℝ) := by
  rw [FiniteKernel.apply_mass, Rat.cast_sum]
  simp only [Rat.cast_mul]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast Dist.mass_nonneg mu j)
      (by exact_mod_cast Dist.mass_nonneg (K j) x)]
  exact Finset.sum_congr rfl fun j _ =>
    ENNReal.ofReal_mul (by exact_mod_cast Dist.mass_nonneg mu j)

/-- Pushing an exact distribution through an exact kernel is PMF binding. -/
theorem toPMF_bind [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (mu : Dist α) (K : FiniteKernel α β) :
    toPMF (FiniteKernel.apply mu K) = (toPMF mu).bind (fun j => toPMF (K j)) := by
  refine PMF.ext fun x => ?_
  rw [toPMF_apply, PMF.bind_apply, tsum_fintype]
  simp only [toPMF_apply]
  exact ofReal_apply_mass_eq mu K x

/-- Application of an exact kernel to an exact distribution, at the measure level. -/
theorem toMeasure_apply [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [Countable α]
    [DecidableEq α] [DecidableEq β]
    (mu : Dist α) (K : FiniteKernel α β) :
    toMeasure (FiniteKernel.apply mu K) = toKernel K ∘ₘ toMeasure mu := by
  show ((toPMF (FiniteKernel.apply mu K)).toMeasure) =
    (toKernel K) ∘ₘ (toPMF mu).toMeasure
  rw [toPMF_bind, PMF.toMeasure_bind]
  rfl

/-! ### Kernel composition and iteration -/

/-- Composition of exact kernels, with the correct orientation: Shufflemath's
`comp K L` executes `K` first, and Tau Ceti's `∘ₖ` composes right-to-left, so
`toKernel (comp K L) = toKernel L ∘ₖ toKernel K`. -/
theorem toKernel_comp [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] [MeasurableSingletonClass γ]
    [Countable α] [Countable β] [Countable γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (K : FiniteKernel α β) (L : FiniteKernel β γ) :
    toKernel (FiniteKernel.comp K L) = toKernel L ∘ₖ toKernel K := by
  refine Kernel.ext fun x => ?_
  rw [Kernel.comp_apply, toKernel_apply K x, toKernel_apply]
  show ((toPMF (FiniteKernel.apply (K x) L)).toMeasure) =
    (toKernel L) ∘ₘ (toPMF (K x)).toMeasure
  rw [toPMF_bind, PMF.toMeasure_bind]
  rfl

/-- Iterated exact kernels become iterated Markov kernels. -/
theorem toKernel_compPow [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] (K : FiniteKernel α α) (n : Nat) :
    toKernel (FiniteKernel.compPow K n) = (toKernel K) ^ n := by
  induction n with
  | zero =>
    rw [FiniteKernel.compPow_zero, toKernel_identity, pow_zero]
    rfl
  | succ n ih =>
    rw [FiniteKernel.compPow_succ, toKernel_comp (FiniteKernel.compPow K n) K, ih]
    show (toKernel K) * (toKernel K) ^ n = (toKernel K) ^ (n + 1)
    exact (pow_succ' (toKernel K) n).symm

/-- Multi-step observation: running an exact kernel `n` steps from `mu` and reading the
measure is the `n`-th power of the kernel applied to the measure. -/
theorem toMeasure_run [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] (K : FiniteKernel α α) (n : Nat) (mu : Dist α) :
    toMeasure (FiniteKernel.run K n mu) = ((toKernel K) ^ n) ∘ₘ toMeasure mu := by
  rw [FiniteKernel.run_compPow, toMeasure_apply, toKernel_compPow]

/-- Pushforward of an exact distribution along a function, at the measure level. -/
theorem toMeasure_map_deterministic [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α]
    [MeasurableSingletonClass β] [Countable α] [DecidableEq α] [DecidableEq β]
    (mu : Dist α) (f : α → β) :
    toMeasure (mu.map f) = toKernel (FiniteKernel.deterministic f) ∘ₘ toMeasure mu := by
  rw [← FiniteKernel.apply_deterministic_eq_map mu f, toMeasure_apply]

/-! ### Stationarity and detailed balance -/

/-- Stationarity in exact rational form: `toKernel K` leaves `toMeasure mu` invariant iff the
exact masses satisfy the balance equation `mass mu y = ∑ x, mass mu x * mass (K x) y` for
every state `y`. -/
theorem isInvariant_toKernel_iff [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] (mu : Dist α) (K : FiniteKernel α α) :
    (toKernel K).Invariant (toMeasure mu) ↔
      ∀ y, (Dist.mass mu y : ℝ) =
        ∑ x, (Dist.mass mu x : ℝ) * (Dist.mass (K x) y : ℝ) := by
  show (Kernel.ofPMF (fun x => toPMF (K x))).Invariant ((toPMF mu).toMeasure) ↔
    ∀ y, (Dist.mass mu y : ℝ) =
      ∑ x, (Dist.mass mu x : ℝ) * (Dist.mass (K x) y : ℝ)
  rw [Kernel.invariant_ofPMF_toMeasure_iff (fun x => toPMF (K x)) (toPMF mu)]
  simp only [tsum_fintype, toPMF_apply]
  have hy (y : α) :
      (∑ x : α, ENNReal.ofReal (↑(Dist.mass mu x) : ℝ) *
          ENNReal.ofReal (↑(Dist.mass (K x) y) : ℝ) =
        ENNReal.ofReal (↑(Dist.mass mu y) : ℝ)) ↔
      ((∑ x : α, (↑(Dist.mass mu x) : ℝ) * (↑(Dist.mass (K x) y) : ℝ)) =
        (↑(Dist.mass mu y) : ℝ)) := by
    rw [← ofReal_finset_sum_mul (fun x _ => by exact_mod_cast Dist.mass_nonneg mu x)
      (fun x _ => by exact_mod_cast Dist.mass_nonneg (K x) y)]
    exact ofReal_inj_nonneg
      (Finset.sum_nonneg fun x _ =>
        mul_nonneg (by exact_mod_cast Dist.mass_nonneg mu x)
          (by exact_mod_cast Dist.mass_nonneg (K x) y))
      (by exact_mod_cast Dist.mass_nonneg mu y)
  simp only [hy]
  constructor <;> intro h <;> intro y <;> exact (h y).symm

/-- Detailed balance in exact rational form: `toKernel K` is reversible with respect to
`toMeasure mu` iff the exact masses satisfy
`mass mu x * mass (K x) y = mass mu y * mass (K y) x` for every pair of states. -/
theorem isReversible_toKernel_iff [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [DecidableEq α] (mu : Dist α) (K : FiniteKernel α α) :
    (toKernel K).IsReversible (toMeasure mu) ↔
      ∀ x y, (↑(Dist.mass mu x) : ℝ) * (↑(Dist.mass (K x) y) : ℝ) =
        (↑(Dist.mass mu y) : ℝ) * (↑(Dist.mass (K y) x) : ℝ) := by
  show (Kernel.ofPMF (fun x => toPMF (K x))).IsReversible ((toPMF mu).toMeasure) ↔
    ∀ x y, (↑(Dist.mass mu x) : ℝ) * (↑(Dist.mass (K x) y) : ℝ) =
      (↑(Dist.mass mu y) : ℝ) * (↑(Dist.mass (K y) x) : ℝ)
  rw [Kernel.isReversible_ofPMF_toMeasure_iff (fun x => toPMF (K x)) (toPMF mu)]
  simp only [toPMF_apply]
  have hxy (x y : α) :
      (ENNReal.ofReal (↑(Dist.mass mu x) : ℝ) *
          ENNReal.ofReal (↑(Dist.mass (K x) y) : ℝ) =
        ENNReal.ofReal (↑(Dist.mass mu y) : ℝ) *
          ENNReal.ofReal (↑(Dist.mass (K y) x) : ℝ)) ↔
      ((↑(Dist.mass mu x) : ℝ) * (↑(Dist.mass (K x) y) : ℝ) =
        (↑(Dist.mass mu y) : ℝ) * (↑(Dist.mass (K y) x) : ℝ)) := by
    rw [← ENNReal.ofReal_mul (by exact_mod_cast Dist.mass_nonneg mu x),
      ← ENNReal.ofReal_mul (by exact_mod_cast Dist.mass_nonneg mu y)]
    exact ofReal_inj_nonneg
      (mul_nonneg (by exact_mod_cast Dist.mass_nonneg mu x)
        (by exact_mod_cast Dist.mass_nonneg (K x) y))
      (mul_nonneg (by exact_mod_cast Dist.mass_nonneg mu y)
        (by exact_mod_cast Dist.mass_nonneg (K y) x))
  simp only [hxy]

/-! ### Total variation distance -/

/-- Total variation distance, accounting explicitly for the normalization conventions:
Shufflemath's exact `Dist.tv` is the half-ℓ¹ distance over exact rationals, while
Mathlib/Tau Ceti `tvDist` is the full ℓ¹ distance of singleton masses. The two are
related by a factor of two. -/
theorem dist_tv_eq_tvDist_div_two [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (mu nu : Dist α) :
    (Dist.tv mu nu : ℝ) = MeasureTheory.tvDist (toMeasure mu) (toMeasure nu) / 2 := by
  simp only [Dist.tv, vectorTV]
  rw [MeasureTheory.tvDist_eq_tsum_abs_singleton, tsum_fintype]
  simp only [toMeasure_real_singleton]
  rw [Rat.cast_mul, Rat.cast_sum]
  have hterm (x : α) : ((|Dist.mass mu x - Dist.mass nu x| : Rat) : ℝ) =
      |(Dist.mass mu x : ℝ) - (Dist.mass nu x : ℝ)| := by
    rw [← abs_ratCast (Dist.mass mu x - Dist.mass nu x), Rat.cast_sub]
  simp_rw [hterm]
  have hhalf : ((1 / 2 : Rat) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf]
  linarith

end TauCetiBridge

end Shufflemath