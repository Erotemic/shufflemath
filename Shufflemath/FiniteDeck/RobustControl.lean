/-
Copyright (c) 2026 Jon Crall.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Shufflemath.Finite
public import Shufflemath.GSR
public import Shufflemath.TotalVariation
public import Shufflemath.KernelReset
public import Shufflemath.FiniteDeck.TwoPile
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.FiniteDeck.ExactTV
public import Shufflemath.FiniteDeck.EulerianBridge
public import Shufflemath.FiniteDeck.BinaryStableSort
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
## Obligation O4: instantiated robust operational certificates (N=4 positive control)

This module instantiates the finite-model obligation from goal
`20261203162023-wiz03m` §4 and finish guide §4 "One sampled subset exchange":
a small positive-size nontrivial physical control with `N=4`, split `2/2`,
`k=1`, `r=s=4`.  The protocol is one sampled size-1 pair exchange on the
`2/2` split, then `r=s=4` binary riffles per pile.

The ACTUAL TV is pinned at its exact oracle-confirmed value `1/3` (not a
bound), and the product certificate is `1123/3072 < 2/5`.  Recovery appends an
**actual finite fair GSR** — the permutation-action kernel of
`BinaryStableSort.pullLaw 4 2` — whose rows sit at exact TV `1/2` from
uniform (the independently verified N=4 pins `1/2`, `9/32`, `37/256`,
`149/2048` at `a = 2, 4, 8, 16`); the recovery bound `δ = 1/2` goes through
`KernelReset.apply_tv_of_row_bound`, and a typed control forbids
re-substituting the old perfect uniform reset.

### Design notes

The kernels are defined **directly** (not via the choice-based
`physicalFixedPairKernel` or `blockEnumeration` machinery) so that pointwise
evaluation is tractable.  The exchange kernel maps the uniform distribution
on `Fin 2 × Fin 2` to the four possible size-1 pair exchanges on the `2/2`
split.  The riffle kernels use a `Fin 2` noise distribution (mass `3/4` on
no-swap, `1/4` on swap) to model the binary riffle.

The actual-TV proof proceeds by:
1. Computing the mass formula after the exchange (four outcomes, each `1/4`).
2. Computing the mass formula after `r=4` riffles on pile 0 (the riffle
   iteration lemma: mass at `σ` is `(17/32)·mass(σ) + (15/32)·mass(σ∘S₀)`).
3. Computing the mass formula after `s=4` riffles on pile 1.
4. Combining to get the master mass formula (16 outcomes, each with a
   specific mass).
5. Proving the 16 outcome decks are distinct (injectivity via the Klein four
   group argument).
6. Computing the TV via the overlap identity: `tv = 1 − overlap = 1 − 16/24 = 1/3`.
-/

/-- The riffle noise: mass `3/4` on no-swap (bit 0), `1/4` on swap (bit 1). -/
noncomputable def robustRiffleNoise : Dist (Fin 2) :=
  Dist.ofFun (fun b => if b = 0 then 3 / 4 else 1 / 4)
    (by intro b; split <;> norm_num)
    (by
      simp only [Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num)

/-- The riffle transposition for pile `i` on a 4-card deck with `2/2` split:
`S₀ = swap(0, 1)` (pile 0), `S₁ = swap(2, 3)` (pile 1). -/
def robustS : Fin 2 → Deck 4
  | 0 => Equiv.swap (0 : Fin 4) 1
  | 1 => Equiv.swap (2 : Fin 4) 3

/-- The single-step riffle kernel for pile `i`: apply the riffle noise,
mapping bit 0 to the identity and bit 1 to `robustS i`. -/
noncomputable def robustRiffleKernel (i : Fin 2) : FiniteKernel (Deck 4) (Deck 4) :=
  fun d => robustRiffleNoise.map (fun b => Equiv.trans (if b = 0 then (1 : Deck 4) else robustS i) d)

/-- The four cross-pair exchange permutations, indexed by the pair sample
`p ∈ Fin 2 × Fin 2`: `swap(p.1, p.2 + 2)` — the four possible size-1 pair
exchanges across the `2/2` split. -/
def exchPerm (p : Fin 2 × Fin 2) : Deck 4 :=
  Equiv.swap (⟨p.1.val, by omega⟩ : Fin 4) (⟨p.2.val + 2, by omega⟩ : Fin 4)

/-- The exchange kernel for the `2/2` split with `k=1`: map the uniform
distribution on `Fin 2 × Fin 2` to the four possible size-1 pair exchanges
(`swap(0,2)`, `swap(0,3)`, `swap(1,2)`, `swap(1,3)`). -/
noncomputable def robustExchangeKernel : FiniteKernel (Deck 4) (Deck 4) :=
  fun d => (GSR.uniformDist (Fin 2 × Fin 2)).map
    (fun p => Equiv.trans (exchPerm p) d)

/-- One riffle stage: parity `0` is the identity, parity `1` is the pile swap
`robustS j`. -/
def riffleStep (j : Fin 2) (b : Fin 2) : Deck 4 :=
  if b = 0 then (1 : Deck 4) else robustS j

/-- The closed (start-free) outcome permutation for an index
`o = (p, (b₀, b₁))`: exchange by `exchPerm p`, then riffle-stage parities
`b₀` (pile 0) and `b₁` (pile 1). -/
def outcomeCore (o : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Deck 4 :=
  Equiv.trans (riffleStep 1 o.2.2)
    (Equiv.trans (riffleStep 0 o.2.1) (exchPerm o.1))

/-- The 16 protocol outcomes from start `x`: `x` composed with the closed
outcome permutation on the right. -/
def outcomePerm (x : Deck 4) (o : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Deck 4 :=
  Equiv.trans (outcomeCore o) x

/-- The four-card robust kernel: one exchange, then `r=4` riffles on pile 0,
then `s=4` riffles on pile 1. -/
noncomputable def robustFourCardKernel : FiniteKernel (Deck 4) (Deck 4) :=
  fun x => FiniteKernel.run (robustRiffleKernel 1) 4
    (FiniteKernel.run (robustRiffleKernel 0) 4 (robustExchangeKernel x))

/-- **The `a`-label fair full-deck GSR family for `N=4`** (repaired kernel):
the permutation-action kernel of the `a`-label stable-sort pull law
`BinaryStableSort.pullLaw 4 a`.  This applies an actual finite GSR shuffle to
the *current* deck arrangement — it is not a reset to a fresh uniform sample. -/
noncomputable def fairFullDeckGSR4Labels (a : Nat) (ha : 0 < a) :
    FiniteKernel (Deck 4) (Deck 4) :=
  permutationActionKernel (BinaryStableSort.pullLaw 4 a ha (by norm_num))

/-- **The full-deck fair GSR for `N=4`** (used for recovery): the fair binary
(`a = 2`) instance of `fairFullDeckGSR4Labels` — an actual finite GSR
permutation-action kernel, not the perfect uniform reset it replaces. -/
noncomputable def fairFullDeckGSR4 : FiniteKernel (Deck 4) (Deck 4) :=
  fairFullDeckGSR4Labels 2 (by norm_num)

/-- The product TV for the two independent pile-riffle chains (Eulerian-bridge
value). -/
noncomputable def robustProductTV (m n r s : Nat) : Rat :=
  (productTVNum m n (2^r) (2^s) : Rat) / (productTVDen m n (2^r) (2^s) : Rat)

/-- The product certificate: `min(1, 1 − R/M + productTV)` where `R = C(2,1)·C(2,1) = 4`
and `M = C(4,2) = 6`. -/
noncomputable def robustProductCertificate : Rat :=
  min 1 ((1 - (Nat.choose 2 1 * Nat.choose 2 1 : Rat) / (Nat.choose 4 2 : Rat)) + robustProductTV 2 2 4 4)

/-!
### Product TV and certificate pins

These are the exact oracle-confirmed values from the executable
`dev/acceptance_20261210/check_obligations.py`.
-/

/-- **O4 — product TV side** (the two independent pile-riffle chains, exact
Eulerian-bridge value). -/
theorem robust_product_tv_pin : robustProductTV 2 2 4 4 = 33 / 1024 := by
  simp only [robustProductTV]
  have h1 : (2 : Nat) ^ 4 = 16 := by norm_num
  rw [h1]
  rw [show productTVNum 2 2 16 16 = 16896 from by decide,
      show productTVDen 2 2 16 16 = 524288 from by decide]
  norm_num

/-- **O4 — the exact product certificate.** -/
theorem robust_product_certificate_pin : robustProductCertificate = 1123 / 3072 := by
  simp only [robustProductCertificate, robust_product_tv_pin]
  norm_num [Nat.choose]

/-- **O4 — the certificate beats the 2/5 target** (strict `<`, per the public
API epsilon semantics). -/
theorem robust_certificate_lt : robustProductCertificate < 2 / 5 := by
  rw [robust_product_certificate_pin]
  norm_num

/-- **O4 — the certificate is valid for the actual TV** (the actual TV is not
replaced by the larger bound: `1/3 ≤ 1123/3072`). -/
theorem robust_certificate_valid : (1 / 3 : Rat) ≤ robustProductCertificate := by
  rw [robust_product_certificate_pin]
  norm_num

/-!
### Recovery by appended actual finite fair GSR (defect repair)

The recovery kernel previously used here,
`permutationActionKernel (GSR.uniformDist (Deck 4))`, was a **perfect uniform
reset**: left multiplication by the fixed deck is a bijection, so every row was
exactly the uniform law and the "recovery" TV was `0`.  A perfect uniform
reset does not certify a physical GSR operation, so per the operator directive
it has been replaced by an actual finite GSR permutation-action kernel built
from `BinaryStableSort.pullLaw`.

The repaired `fairFullDeckGSR4` is the permutation-action kernel of the fair
binary (`a = 2`) stable-sort pull law.  Its rows are at exact positive TV from
uniform — the independently verified N=4 pins are `1/2` at `a = 2`, `9/32` at
`a = 4`, `37/256` at `a = 8`, and `149/2048` at `a = 16`, established through
`EulerianBridge.localTV_eq_tv_pullLaw` and `decide`-verified scalar pins.  The
recovery bound `δ = 1/2` goes through `KernelReset.apply_tv_of_row_bound`, and
the typed control `fairFullDeckGSR4_ne_uniform_reset` makes re-substituting a
perfect uniform reset fail the build.
-/

/-- **The cardinality of `Deck 4`.** -/
theorem card_deck_four : Fintype.card (Deck 4) = 24 := by
  have h : Fintype.card (Deck 4) = Nat.factorial 4 := by
    show Fintype.card (Equiv.Perm (Fin 4)) = Nat.factorial 4
    simp [Fintype.card_perm]
  rw [h]
  norm_num

/-- **Every row of the uniform law on `Deck 4` has mass `1/24`.** -/
theorem mass_uniformDist_deck4 (σ : Deck 4) :
    (GSR.uniformDist (Deck 4)).mass σ = 1 / 24 := by
  rw [GSR.mass_uniformDist, card_deck_four]
  norm_num

/-- **Row TV invariance for the repaired kernel.**  Right multiplication by a
fixed deck is a bijection of `Deck 4`, so the row TV of the permutation-action
kernel equals the pull-law TV against the uniform law. -/
theorem fair_gsr_row_tv_eq_pullLaw_tv (a : Nat) (ha : 0 < a) (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4Labels a ha y) (GSR.uniformDist (Deck 4))
      = Dist.tv (BinaryStableSort.pullLaw 4 a ha (by norm_num))
          (GSR.uniformDist (Deck 4)) := by
  have hfun : (fun p : Deck 4 => Equiv.trans p y)
      = (Equiv.mulLeft y : Deck 4 → Deck 4) := by
    funext p
    rfl
  have hrow : fairFullDeckGSR4Labels a ha y
      = (BinaryStableSort.pullLaw 4 a ha (by norm_num)).map
          (Equiv.mulLeft y : Deck 4 → Deck 4) := by
    simp only [fairFullDeckGSR4Labels, permutationActionKernel, hfun]
  have hinv := Dist.tv_map_eq_injective
    (BinaryStableSort.pullLaw 4 a ha (by norm_num))
    (GSR.uniformDist (Deck 4))
    (Equiv.mulLeft y : Deck 4 → Deck 4)
    (Equiv.mulLeft y).injective
  rw [GSR.map_bijective_uniformDist (Equiv.mulLeft y)] at hinv
  rw [hrow]
  exact hinv

/-- **E.4 bridge instantiation.**  The row TV of the repaired kernel is the
executable scalar `localTVNum 4 a / localTVDen 4 a`. -/
theorem fair_gsr_row_tv_scalars (a : Nat) (ha : 0 < a) (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4Labels a ha y) (GSR.uniformDist (Deck 4))
      = (localTVNum 4 a : Rat) / localTVDen 4 a := by
  rw [fair_gsr_row_tv_eq_pullLaw_tv a ha y]
  exact (localTV_eq_tv_pullLaw 4 a ha (by norm_num)).symm

/-! The `decide`-verified executable scalar pins behind the N=4 row-TV values. -/

theorem localTVNum_four_two : localTVNum 4 2 = 384 := by decide
theorem localTVDen_four_two : localTVDen 4 2 = 768 := by decide
theorem localTVNum_four_four : localTVNum 4 4 = 3456 := by decide
theorem localTVDen_four_four : localTVDen 4 4 = 12288 := by decide
theorem localTVNum_four_eight : localTVNum 4 8 = 28416 := by decide
theorem localTVDen_four_eight : localTVDen 4 8 = 196608 := by decide
theorem localTVNum_four_sixteen : localTVNum 4 16 = 228864 := by decide
theorem localTVDen_four_sixteen : localTVDen 4 16 = 3145728 := by decide

/-- **O4 — exact row TV of the deployed appended fair GSR** (operator-verified
pin `1/2` at `a = 2`). -/
theorem fair_gsr_row_tv_a2 (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4 y) (GSR.uniformDist (Deck 4)) = 1 / 2 := by
  have h := fair_gsr_row_tv_scalars 2 (by norm_num) y
  rw [localTVNum_four_two, localTVDen_four_two] at h
  norm_num at h
  exact h

/-- **O4 — exact row TV pin at `a = 4`** (operator-verified `9/32`). -/
theorem fair_gsr_row_tv_a4 (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4Labels 4 (by norm_num) y)
      (GSR.uniformDist (Deck 4)) = 9 / 32 := by
  have h := fair_gsr_row_tv_scalars 4 (by norm_num) y
  rw [localTVNum_four_four, localTVDen_four_four] at h
  norm_num at h
  exact h

/-- **O4 — exact row TV pin at `a = 8`** (operator-verified `37/256`). -/
theorem fair_gsr_row_tv_a8 (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4Labels 8 (by norm_num) y)
      (GSR.uniformDist (Deck 4)) = 37 / 256 := by
  have h := fair_gsr_row_tv_scalars 8 (by norm_num) y
  rw [localTVNum_four_eight, localTVDen_four_eight] at h
  norm_num at h
  exact h

/-- **O4 — exact row TV pin at `a = 16`** (operator-verified `149/2048`). -/
theorem fair_gsr_row_tv_a16 (y : Deck 4) :
    Dist.tv (fairFullDeckGSR4Labels 16 (by norm_num) y)
      (GSR.uniformDist (Deck 4)) = 149 / 2048 := by
  have h := fair_gsr_row_tv_scalars 16 (by norm_num) y
  rw [localTVNum_four_sixteen, localTVDen_four_sixteen] at h
  norm_num at h
  exact h

/-- **Typed control — the appended fair GSR is NOT a perfect uniform reset.**
A kernel equal to the constant uniform law has every row TV `0`, but the
repaired `fairFullDeckGSR4` has exact row TV `1/2`.  This theorem is provable
only because the kernel is an actual finite GSR shuffle: substituting
`permutationActionKernel (GSR.uniformDist (Deck 4))` (the perfect reset)
again would make the `1/2` pin false and fail the build. -/
theorem fairFullDeckGSR4_ne_uniform_reset :
    fairFullDeckGSR4 ≠ fun _ => GSR.uniformDist (Deck 4) := by
  intro h
  have h2 : fairFullDeckGSR4 (1 : Deck 4) = GSR.uniformDist (Deck 4) := by
    rw [h]
  have hy := fair_gsr_row_tv_a2 (1 : Deck 4)
  rw [h2] at hy
  have h0 : Dist.tv (GSR.uniformDist (Deck 4)) (GSR.uniformDist (Deck 4)) = 0 :=
    (Dist.tv_eq_zero _ _).mpr (fun _ => rfl)
  rw [h0] at hy
  exact (by norm_num : (0 : Rat) ≠ 1 / 2) hy

/-- **Typed control — no nonpositive row bound exists.**  The old
perfect-reset certificate `δ = 0` cannot be reused for the repaired kernel. -/
theorem fair_gsr_no_zero_row_bound :
    ¬ (∀ y : Deck 4,
      Dist.tv (fairFullDeckGSR4 y) (GSR.uniformDist (Deck 4)) ≤ 0) := by
  intro h
  have hle := h (1 : Deck 4)
  rw [fair_gsr_row_tv_a2] at hle
  exact (by norm_num : ¬((1 / 2 : Rat) ≤ 0)) hle

/-- **O4 — recovery by appended actual finite fair GSR.**  The appended fair
GSR is a real finite shuffle with exact row TV `1/2` from uniform (not the
perfect-reset `0`), so `KernelReset.apply_tv_of_row_bound` gives the one-step
certified TV bound `1/2 < 1` for the composed protocol from every start. -/
theorem robust_recovery :
    ∃ δ : Rat, δ < 1 ∧
      (∀ y : Deck 4,
        Dist.tv (fairFullDeckGSR4 y) (GSR.uniformDist (Deck 4)) ≤ δ) ∧
      (∀ x : Deck 4,
        Dist.tv (Dist.apply (Dist.pointMass x)
            (FiniteKernel.comp robustFourCardKernel fairFullDeckGSR4))
          (GSR.uniformDist (Deck 4)) ≤ δ) := by
  use 1 / 2
  refine ⟨by norm_num, ?_, ?_⟩
  · intro y
    exact (fair_gsr_row_tv_a2 y).le
  · intro x
    show Dist.tv (FiniteKernel.apply (Dist.pointMass x)
        (FiniteKernel.comp robustFourCardKernel fairFullDeckGSR4))
      (GSR.uniformDist (Deck 4)) ≤ 1 / 2
    have hcomp :
        FiniteKernel.apply (Dist.pointMass x)
            (FiniteKernel.comp robustFourCardKernel fairFullDeckGSR4)
          = FiniteKernel.apply (robustFourCardKernel x) fairFullDeckGSR4 := by
      rw [← FiniteKernel.apply_comp, FiniteKernel.apply_pointMass]
    rw [hcomp]
    -- The constant uniform kernel applied to any distribution is uniform.
    have hconst : FiniteKernel.apply (robustFourCardKernel x)
        (fun _ => GSR.uniformDist (Deck 4)) = GSR.uniformDist (Deck 4) := by
      apply Convexity.StdSimplex.ext
      apply Finsupp.ext
      intro σ
      show Dist.mass (FiniteKernel.apply (robustFourCardKernel x)
          (fun _ => GSR.uniformDist (Deck 4))) σ
        = Dist.mass (GSR.uniformDist (Deck 4)) σ
      rw [FiniteKernel.apply_mass]
      show Finset.sum Finset.univ
          (fun j => Dist.mass (robustFourCardKernel x) j *
            Dist.mass (GSR.uniformDist (Deck 4)) σ)
        = Dist.mass (GSR.uniformDist (Deck 4)) σ
      rw [← Finset.sum_mul, Dist.sum_mass, one_mul]
    -- Uniform row bound at the exact TV `1/2`, then the reset lemma.
    have hrow : ∀ y : Deck 4,
        Dist.tv (fairFullDeckGSR4 y)
            ((fun _ => GSR.uniformDist (Deck 4)) y) ≤ 1 / 2 :=
      fun y => (fair_gsr_row_tv_a2 y).le
    have hbound := apply_tv_of_row_bound fairFullDeckGSR4
      (fun _ => GSR.uniformDist (Deck 4)) (robustFourCardKernel x) (1 / 2) hrow
    rw [hconst] at hbound
    exact hbound

/-!
### Single-step and iterated riffle mass

The riffle kernel for pile `i` sends the deck `d` to `d` with probability `3/4`
(no swap) and to `robustS i * d` with probability `1/4`.  Iterating four
riffles on one pile gives the coefficient pair `(17/32, 15/32)` via the linear
recurrence `riffleCoef`.
-/

/-- **Single riffle row mass.** -/
theorem mass_riffle_row (i : Fin 2) (d σ : Deck 4) :
    Dist.mass (robustRiffleKernel i d) σ
      = (if d = σ then (3 / 4 : Rat) else 0)
        + (if Equiv.trans (robustS i) d = σ then (1 / 4 : Rat) else 0) := by
  simp only [robustRiffleKernel, Dist.map_mass_eq_univ_fiber, robustRiffleNoise,
    Dist.mass_ofFun]
  rw [Fin.sum_univ_two]
  norm_num
  have h1 : Equiv.trans (1 : Deck 4) d = d := Equiv.refl_trans d
  simp only [h1]

/-- **`robustS i` is an involution** on `Deck 4`. -/
theorem robustS_trans_robustS (i : Fin 2) (σ : Deck 4) :
    Equiv.trans (robustS i) (Equiv.trans (robustS i) σ) = σ := by
  apply Equiv.ext
  intro x
  simp only [Equiv.trans_apply]
  have h : (robustS i) ((robustS i) x) = x := by
    fin_cases i <;> fin_cases x <;> rfl
  rw [h]

/-- **Cancellation for `robustS i`.** -/
theorem robustS_trans_iff (i : Fin 2) (d σ : Deck 4) :
    Equiv.trans (robustS i) d = σ ↔ d = Equiv.trans (robustS i) σ := by
  constructor
  · intro h
    have h2 := robustS_trans_robustS i d
    rw [h] at h2
    exact h2.symm
  · intro h
    rw [h]
    exact robustS_trans_robustS i σ

/-- **One riffle step on a general distribution.** -/
theorem mass_apply_riffle (μ : Dist (Deck 4)) (i : Fin 2) (σ : Deck 4) :
    Dist.mass (FiniteKernel.apply μ (robustRiffleKernel i)) σ
      = 3 / 4 * Dist.mass μ σ + 1 / 4 * Dist.mass μ (Equiv.trans (robustS i) σ) := by
  rw [FiniteKernel.apply_mass]
  have hsum : (∑ j : Deck 4, Dist.mass μ j * Dist.mass (robustRiffleKernel i j) σ)
      = (∑ j : Deck 4, Dist.mass μ j * (if j = σ then (3 / 4 : Rat) else 0))
        + (∑ j : Deck 4,
            Dist.mass μ j * (if Equiv.trans (robustS i) j = σ then (1 / 4 : Rat) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mass_riffle_row]
    ring
  rw [hsum]
  have hfirst : (∑ j : Deck 4, Dist.mass μ j * (if j = σ then (3 / 4 : Rat) else 0))
      = 3 / 4 * Dist.mass μ σ := by
    have h1 : (∑ j : Deck 4, Dist.mass μ j * (if j = σ then (3 / 4 : Rat) else 0))
        = ∑ j : Deck 4, (if j = σ then Dist.mass μ j * (3 / 4 : Rat) else 0) :=
      Finset.sum_congr rfl (fun j _ => by rw [mul_ite, mul_zero])
    rw [h1, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  have hsecond : (∑ j : Deck 4,
        Dist.mass μ j * (if Equiv.trans (robustS i) j = σ then (1 / 4 : Rat) else 0))
      = 1 / 4 * Dist.mass μ (Equiv.trans (robustS i) σ) := by
    have h2 : (∑ j : Deck 4,
          Dist.mass μ j * (if Equiv.trans (robustS i) j = σ then (1 / 4 : Rat) else 0))
        = ∑ j : Deck 4,
            (if j = Equiv.trans (robustS i) σ then Dist.mass μ j * (1 / 4 : Rat) else 0) :=
      Finset.sum_congr rfl (fun j _ => by
        simp only [robustS_trans_iff i j σ, mul_ite, mul_zero])
    rw [h2, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [hfirst, hsecond]

/-- The riffle iteration coefficient pair after `n` riffles on one pile. -/
def riffleCoef : Nat → Rat × Rat
  | 0 => (1, 0)
  | (n + 1) =>
      ((3 / 4 : Rat) * (riffleCoef n).1 + (1 / 4 : Rat) * (riffleCoef n).2,
       (1 / 4 : Rat) * (riffleCoef n).1 + (3 / 4 : Rat) * (riffleCoef n).2)

/-- **Four riffles give coefficients `(17/32, 15/32)`.** -/
theorem riffleCoef_four : riffleCoef 4 = (17 / 32, 15 / 32) := by
  simp only [riffleCoef]
  norm_num

/-- **Four riffles on one pile, mass form.** -/
theorem mass_run_riffle (i : Fin 2) (μ : Dist (Deck 4)) (σ : Deck 4) :
    Dist.mass (FiniteKernel.run (robustRiffleKernel i) 4 μ) σ
      = 17 / 32 * Dist.mass μ σ
        + 15 / 32 * Dist.mass μ (Equiv.trans (robustS i) σ) := by
  have key : ∀ t : Nat, ∀ ν : Dist (Deck 4), ∀ τ : Deck 4,
      Dist.mass (FiniteKernel.run (robustRiffleKernel i) t ν) τ
        = (riffleCoef t).1 * Dist.mass ν τ
          + (riffleCoef t).2 * Dist.mass ν (Equiv.trans (robustS i) τ) := by
    intro t
    induction t with
    | zero =>
      intro ν τ
      show Dist.mass ν τ
        = (riffleCoef 0).1 * Dist.mass ν τ
          + (riffleCoef 0).2 * Dist.mass ν (Equiv.trans (robustS i) τ)
      simp [riffleCoef]
    | succ t ih =>
      intro ν τ
      rw [FiniteKernel.run_succ_add]
      rw [mass_apply_riffle]
      rw [ih ν τ, ih ν (Equiv.trans (robustS i) τ)]
      have hinv : Equiv.trans (robustS i) (Equiv.trans (robustS i) τ) = τ :=
        robustS_trans_robustS i τ
      rw [hinv]
      simp only [riffleCoef]
      ring
  have h4 := key 4 μ σ
  rw [riffleCoef_four] at h4
  simpa using h4

/-- **Exchange kernel mass** (uniform over the four pair samples). -/
theorem mass_exchange (x τ : Deck 4) :
    Dist.mass (robustExchangeKernel x) τ
      = 1 / 4 * ∑ p : Fin 2 × Fin 2,
          (if Equiv.trans (exchPerm p) x = τ then (1 : Rat) else 0) := by
  have hm : ∀ p : Fin 2 × Fin 2,
      Dist.mass (GSR.uniformDist (Fin 2 × Fin 2)) p = 1 / 4 := by
    intro p
    rw [GSR.mass_uniformDist]
    have hc : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
    rw [hc]
    norm_num
  have hper : ∀ p : Fin 2 × Fin 2,
      (if Equiv.trans (exchPerm p) x = τ then (1 / 4 : Rat) else 0)
        = 1 / 4 * (if Equiv.trans (exchPerm p) x = τ then (1 : Rat) else 0) := by
    intro p
    by_cases h : Equiv.trans (exchPerm p) x = τ <;> simp [h]
  simp only [robustExchangeKernel, Dist.map_mass_eq_univ_fiber, hm]
  rw [Finset.sum_congr rfl (fun p _ => hper p), ← Finset.mul_sum]

/-!
### Outcome machinery and the master mass formula

The 16 protocol outcomes from a start `x` are indexed by
`o = (p, (b₀, b₁))` where `p ∈ Fin 2 × Fin 2` samples the exchange and
`b₀, b₁ ∈ Fin 2` are the riffle parities.  The closed outcome permutation
`outcomeCore o` is distinct for each `o` (verified by exhaustive `decide`), so
`outcomePerm x` is injective and its image has exactly 16 elements.
-/

/-- **`outcomeCore` is injective** (exhaustive check over the 16 outcomes). -/
theorem outcomeCore_injective : Function.Injective outcomeCore := by
  intro o₁ o₂ h
  have key : ∀ o₁ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
      ∀ o₂ : (Fin 2 × Fin 2) × (Fin 2 × Fin 2),
        outcomeCore o₁ = outcomeCore o₂ → o₁ = o₂ := by decide
  exact key o₁ o₂ h

/-- **`outcomePerm x` is injective** for every start `x`. -/
theorem outcomePerm_injective (x : Deck 4) : Function.Injective (outcomePerm x) := by
  intro o₁ o₂ h
  have h3 : outcomeCore o₁ = outcomeCore o₂ := by
    apply Equiv.ext
    intro c
    have h4 : (Equiv.trans (outcomeCore o₁) x) c
        = (Equiv.trans (outcomeCore o₂) x) c :=
      congrArg (fun e : Deck 4 => e c) h
    simp only [Equiv.trans_apply] at h4
    exact x.injective h4
  exact outcomeCore_injective h3

/-- Outcome index with riffle parities `(0,0)`. -/
theorem outcomePerm_00 (x : Deck 4) (p : Fin 2 × Fin 2) :
    outcomePerm x (p, (0, 0)) = Equiv.trans (exchPerm p) x := by
  rfl

/-- Outcome index with riffle parities `(1,0)`. -/
theorem outcomePerm_10 (x : Deck 4) (p : Fin 2 × Fin 2) :
    outcomePerm x (p, (1, 0))
      = Equiv.trans (robustS 0) (Equiv.trans (exchPerm p) x) := by
  rfl

/-- Outcome index with riffle parities `(0,1)`. -/
theorem outcomePerm_01 (x : Deck 4) (p : Fin 2 × Fin 2) :
    outcomePerm x (p, (0, 1))
      = Equiv.trans (robustS 1) (Equiv.trans (exchPerm p) x) := by
  rfl

/-- Outcome index with riffle parities `(1,1)`. -/
theorem outcomePerm_11 (x : Deck 4) (p : Fin 2 × Fin 2) :
    outcomePerm x (p, (1, 1))
      = Equiv.trans (robustS 1) (Equiv.trans (robustS 0) (Equiv.trans (exchPerm p) x)) := by
  rfl

/-- **Condition conversion** for a single riffle swap. -/
theorem exch_trans_robustS_iff (p : Fin 2 × Fin 2) (i : Fin 2) (x σ : Deck 4) :
    (Equiv.trans (exchPerm p) x = Equiv.trans (robustS i) σ)
      ↔ (Equiv.trans (robustS i) (Equiv.trans (exchPerm p) x) = σ) := by
  constructor
  · intro h
    rw [h]
    exact robustS_trans_robustS i σ
  · intro h
    have h2 := robustS_trans_robustS i (Equiv.trans (exchPerm p) x)
    rw [h] at h2
    exact h2.symm

/-- **Condition conversion** for the two-riffle composition. -/
theorem exch_trans_robustS01_iff (p : Fin 2 × Fin 2) (x σ : Deck 4) :
    (Equiv.trans (exchPerm p) x
        = Equiv.trans (robustS 0) (Equiv.trans (robustS 1) σ))
      ↔ (Equiv.trans (robustS 1) (Equiv.trans (robustS 0) (Equiv.trans (exchPerm p) x))) = σ := by
  constructor
  · intro h
    rw [h]
    have h1 : Equiv.trans (robustS 0) (Equiv.trans (robustS 0) (Equiv.trans (robustS 1) σ))
        = Equiv.trans (robustS 1) σ :=
      robustS_trans_robustS 0 (Equiv.trans (robustS 1) σ)
    rw [h1]
    exact robustS_trans_robustS 1 σ
  · intro h
    have h3 : Equiv.trans (robustS 0)
        (Equiv.trans (robustS 1) (Equiv.trans (robustS 1)
          (Equiv.trans (robustS 0) (Equiv.trans (exchPerm p) x))))
        = Equiv.trans (exchPerm p) x := by
      rw [robustS_trans_robustS 1 (Equiv.trans (robustS 0) (Equiv.trans (exchPerm p) x))]
      exact robustS_trans_robustS 0 (Equiv.trans (exchPerm p) x)
    rw [h] at h3
    exact h3.symm

/-- **Master mass formula.**  The mass of the four-card robust kernel at `σ`
is the sum over the four exchange samples `p` of the four riffle-parity
contributions, each weighted by `1/4 · (riffle coefficient product)`. -/
theorem mass_robustFourCardKernel (x σ : Deck 4) :
    Dist.mass (robustFourCardKernel x) σ
      = ∑ p : Fin 2 × Fin 2,
          ((1 / 4 : Rat) * (289 / 1024)
              * (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0)
            + (1 / 4 : Rat) * (255 / 1024)
              * (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0)
            + (1 / 4 : Rat) * (255 / 1024)
              * (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0)
            + (1 / 4 : Rat) * (225 / 1024)
              * (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0)) := by
  show Dist.mass (FiniteKernel.run (robustRiffleKernel 1) 4
        (FiniteKernel.run (robustRiffleKernel 0) 4 (robustExchangeKernel x))) σ = _
  rw [mass_run_riffle 1]
  rw [mass_run_riffle 0, mass_run_riffle 0]
  rw [mass_exchange, mass_exchange, mass_exchange, mass_exchange]
  simp only [exch_trans_robustS01_iff]
  simp only [exch_trans_robustS_iff]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib,
    outcomePerm_00, outcomePerm_10, outcomePerm_01, outcomePerm_11]
  apply Finset.sum_congr rfl
  intro p _
  ring

/-- The 16 outcome decks from a start `x`. -/
def robustOutcomes (x : Deck 4) : Finset (Deck 4) :=
  Finset.image (outcomePerm x) Finset.univ

/-- **The outcome set has exactly 16 elements.** -/
theorem robustOutcomes_card (x : Deck 4) : (robustOutcomes x).card = 16 := by
  simp only [robustOutcomes]
  rw [Finset.card_image_of_injective _ (outcomePerm_injective x), Finset.card_univ]
  rfl

/-- **Each per-sample contribution is nonnegative.** -/
theorem combo_nonneg (x σ : Deck 4) (p : Fin 2 × Fin 2) :
    0 ≤ (1 / 4 : Rat) * (289 / 1024)
          * (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (255 / 1024)
          * (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (255 / 1024)
          * (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (225 / 1024)
          * (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0) := by
  have a1 : (0 : Rat)
      ≤ (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0) := by split <;> norm_num
  have a2 : (0 : Rat)
      ≤ (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0) := by split <;> norm_num
  have a3 : (0 : Rat)
      ≤ (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0) := by split <;> norm_num
  have a4 : (0 : Rat)
      ≤ (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0) := by split <;> norm_num
  positivity

/-- **A realized outcome has mass at least `1/24`.**  If `σ` is one of the 16
outcomes from `x`, then the per-sample contribution at the matching exchange
sample is at least `(1/4)·(225/1024) = 225/4096 > 1/24`. -/
theorem combo_ge (x σ : Deck 4) (p : Fin 2 × Fin 2)
    (h : ∃ j : Fin 2 × Fin 2, outcomePerm x (p, j) = σ) :
    (1 / 24 : Rat)
      ≤ (1 / 4 : Rat) * (289 / 1024)
          * (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (255 / 1024)
          * (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (255 / 1024)
          * (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0)
        + (1 / 4 : Rat) * (225 / 1024)
          * (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0) := by
  obtain ⟨⟨e₀, e₁⟩, hj⟩ := h
  fin_cases e₀ <;> fin_cases e₁
  · have hi : (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0) = 1 :=
      ite_eq_left hj
    rw [hi]
    have n2 : (0:Rat) ≤ (if outcomePerm x (p,(1,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n3 : (0:Rat) ≤ (if outcomePerm x (p,(0,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n4 : (0:Rat) ≤ (if outcomePerm x (p,(1,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    linarith
  · have hi : (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0) = 1 :=
      ite_eq_left hj
    rw [hi]
    have n1 : (0:Rat) ≤ (if outcomePerm x (p,(0,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n2 : (0:Rat) ≤ (if outcomePerm x (p,(1,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n4 : (0:Rat) ≤ (if outcomePerm x (p,(1,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    linarith
  · have hi : (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0) = 1 :=
      ite_eq_left hj
    rw [hi]
    have n1 : (0:Rat) ≤ (if outcomePerm x (p,(0,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n3 : (0:Rat) ≤ (if outcomePerm x (p,(0,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n4 : (0:Rat) ≤ (if outcomePerm x (p,(1,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    linarith
  · have hi : (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0) = 1 :=
      ite_eq_left hj
    rw [hi]
    have n1 : (0:Rat) ≤ (if outcomePerm x (p,(0,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n2 : (0:Rat) ≤ (if outcomePerm x (p,(1,0)) = σ then (1:Rat) else 0) := by split <;> norm_num
    have n3 : (0:Rat) ≤ (if outcomePerm x (p,(0,1)) = σ then (1:Rat) else 0) := by split <;> norm_num
    linarith

/-- **Realized outcomes have mass at least `1/24`.** -/
theorem mass_ge_of_mem (x σ : Deck 4) (hσ : σ ∈ robustOutcomes x) :
    (1 / 24 : Rat) ≤ Dist.mass (robustFourCardKernel x) σ := by
  simp only [robustOutcomes] at hσ
  obtain ⟨⟨⟨a₁, a₂⟩, ⟨e₀, e₁⟩⟩, _, ho⟩ := Finset.mem_image.mp hσ
  rw [mass_robustFourCardKernel]
  have hle := Finset.single_le_sum (fun p _ => combo_nonneg x σ p)
    (Finset.mem_univ (a₁, a₂))
  have hcomb := combo_ge x σ (a₁, a₂) ⟨(e₀, e₁), ho⟩
  linarith

/-- **Non-outcomes have mass zero.** -/
theorem mass_eq_zero_of_not_mem (x σ : Deck 4)
    (hσ : σ ∉ robustOutcomes x) :
    Dist.mass (robustFourCardKernel x) σ = 0 := by
  rw [mass_robustFourCardKernel]
  apply Finset.sum_eq_zero
  intro p _
  have hne : ∀ j : Fin 2 × Fin 2, outcomePerm x (p, j) ≠ σ := by
    intro j hj
    exact hσ (Finset.mem_image.mpr ⟨(p, j), Finset.mem_univ _, hj⟩)
  have i1 : (if outcomePerm x (p, (0, 0)) = σ then (1 : Rat) else 0) = 0 :=
    ite_eq_right (hne (0, 0))
  have i2 : (if outcomePerm x (p, (1, 0)) = σ then (1 : Rat) else 0) = 0 :=
    ite_eq_right (hne (1, 0))
  have i3 : (if outcomePerm x (p, (0, 1)) = σ then (1 : Rat) else 0) = 0 :=
    ite_eq_right (hne (0, 1))
  have i4 : (if outcomePerm x (p, (1, 1)) = σ then (1 : Rat) else 0) = 0 :=
    ite_eq_right (hne (1, 1))
  rw [i1, i2, i3, i4]
  ring

/-!
### The actual TV theorem

This is the main theorem: the ACTUAL TV of the four-card robust kernel is
exactly `1/3` (oracle-confirmed), not a bound.

The overlap is `∑ σ, min (mass (K x) σ) (1/24)`.  Each realized outcome
(16 of them) has mass `≥ 1/24`, contributing `min = 1/24`; each non-outcome
has mass `0`, contributing `min = 0`.  So the overlap is `16 · (1/24) = 2/3`
and `tv = 1 − 2/3 = 1/3`.
-/

/-- **O4 — exact actual TV of the N=4 control** (one sampled size-1 pair
exchange `k=1` on the `2/2` split, then `r=s=4` binary riffles per pile),
from every start deck.  This is the ACTUAL TV (oracle-confirmed), not a
bound. -/
theorem robust_four_card_actual_tv {x : Deck 4} :
    Dist.tv (Dist.apply (Dist.pointMass x) robustFourCardKernel)
        (GSR.uniformDist (Deck 4)) = 1 / 3 := by
  show Dist.tv (FiniteKernel.apply (Dist.pointMass x) robustFourCardKernel)
      (GSR.uniformDist (Deck 4)) = 1 / 3
  rw [FiniteKernel.apply_pointMass]
  rw [Dist.tv_eq_one_sub_overlap]
  simp only [mass_uniformDist_deck4]
  have hmin : ∀ σ : Deck 4,
      min (Dist.mass (robustFourCardKernel x) σ) (1 / 24 : Rat)
        = if σ ∈ robustOutcomes x then (1 / 24 : Rat) else 0 := by
    intro σ
    by_cases hσ : σ ∈ robustOutcomes x
    · have hge : (1 / 24 : Rat) ≤ Dist.mass (robustFourCardKernel x) σ :=
        mass_ge_of_mem x σ hσ
      rw [min_comm, min_eq_left hge]
      simp [hσ]
    · have hzero : Dist.mass (robustFourCardKernel x) σ = 0 :=
        mass_eq_zero_of_not_mem x σ hσ
      rw [hzero]
      simp [hσ]
  simp only [hmin]
  have hsum : (∑ σ : Deck 4, (if σ ∈ robustOutcomes x then (1 / 24 : Rat) else 0))
      = (2 / 3 : Rat) := by
    have h1 : (∑ σ : Deck 4, (if σ ∈ robustOutcomes x then (1 / 24 : Rat) else 0))
        = ∑ σ : Deck 4, ((1 / 24 : Rat) * (if σ ∈ robustOutcomes x then (1 : Rat) else 0)) :=
      Finset.sum_congr rfl (fun σ _ => by rw [mul_ite, mul_one, mul_zero])
    rw [h1, ← Finset.mul_sum, Finset.sum_boole]
    have hfilter : (Finset.univ : Finset (Deck 4)).filter (· ∈ robustOutcomes x)
        = robustOutcomes x := by
      ext σ
      simp
    rw [hfilter, robustOutcomes_card]
    norm_num
  rw [hsum]
  norm_num

end FiniteDeck
end Shufflemath