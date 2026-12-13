module

public import Mathlib.Tactic

public import Shufflemath.GSR

public import Shufflemath.TotalVariation

public import Shufflemath.FiniteDeck.TwoPile

/-!
# Balanced periodic control and the aperiodic swap contrast (obligation O5)

Operator rejection 2026-12-10 reopened the finite-model obligations
(`docs/planning/reviews/2026-12-10-operator-rejection-acceptance-checks.md`);
this module discharges **O5** — the compiled balanced periodic control of
strategy `docs/planning/proof-strategies/2026-11-20-deep-structural-hints-for-qwen.md`:

*"a stationary uniform law does not imply convergence. Example: `N=4,m=2,k=2`;
a full exchange deterministically complements the membership, creating
disconnected two-cycles on the membership space. For general connectivity,
allow a positive-probability one-card cross-pile swap, and add laziness for
aperiodicity; ... Prove a positive minorization for some power before seeking
spectral constants."*

Contents:

* `periodicComplementKernel` — the `k=2` full exchange on `Membership 4 2`:
  the deterministic membership complement (`periodic_deterministic`,
  `periodic_two_step` — two-step identity, disconnected two-cycles);
* `periodic_uniform_stationary` — the uniform law is stationary ("balanced");
* `periodic_tv_point_mass` — from a point mass the TV distance to the uniform
  is `5/6` at EVERY time (`run` keeps the state a point mass,
  `run_periodic_pointMass`): stationarity does not imply convergence;
* `swapKernel421` — the `k=1` one-card cross-pile swap contrast: each row is
  the four distinct outcomes at mass `1/4` each (`swap_three_cycle` exhibits
  the odd cycle `{0,1} → {0,2} → {0,3} → {0,1}`, so the chain is aperiodic);
* `swap_minorization_some_power` — a positive minorization for the power
  `m = 2` with constant `alpha = 3/4`, proved BEFORE any spectral constants
  are sought: every two-step mass is at least `1/8 = alpha * (1/6)`.

The swap mass function `swapMass421` is the exact swap distribution
(the fiber-count of `(x, y) ∈ S ×ˢ Sᶜ` under `S.erase x ∪ {y}`), normalized
by the fiber-partition identity; `swapKernel421` is its `Dist.ofFun`
carrier. All numeric pins are `native_decide` computations over the six
memberships.
-/

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-- The membership type is inhabited (a concrete two-subset of `Fin 4`). -/
instance : Nonempty (Membership 4 2) := membership_nonempty 4 2 (by decide)

/-- The number of two-element memberships of `Fin 4`. -/
theorem fourTwo_card : Fintype.card (Membership 4 2) = 6 := by
  native_decide

/-- The complement of a two-subset of `Fin 4`, again a two-subset. -/
def fourTwoCompl (S : Membership 4 2) : Membership 4 2 :=
  ⟨S.valᶜ, by
    rw [Finset.card_compl]
    simp [S.property]⟩

/-- Complementing twice is the identity. -/
theorem fourTwoCompl_compl (S : Membership 4 2) : fourTwoCompl (fourTwoCompl S) = S := by
  apply Subtype.ext
  ext x
  simp [fourTwoCompl]

/-- **O5 — the periodic kernel.**  The `k=2` full exchange on
`Membership 4 2` maps every membership to its complement with mass one: the
deterministic membership complement. -/
noncomputable def periodicComplementKernel : Membership 4 2 → Dist (Membership 4 2) :=
  fun S => Dist.pointMass (fourTwoCompl S)

/-- The periodic kernel is the deterministic complement: mass one at the
complement, zero everywhere else. -/
theorem periodic_deterministic {S : Membership 4 2} :
    Dist.mass (periodicComplementKernel S) (fourTwoCompl S) = 1 ∧
    ∀ T : Membership 4 2, T ≠ fourTwoCompl S →
      Dist.mass (periodicComplementKernel S) T = 0 := by
  refine ⟨?_, ?_⟩
  · simp [periodicComplementKernel]
  · intro T hT
    simp [periodicComplementKernel, hT]

/-- **O5 — two-step identity.**  The chain lives on disconnected two-cycles:
complementing twice is the identity. -/
theorem periodic_two_step :
    ∀ S T : Membership 4 2,
      Dist.mass (FiniteKernel.apply (periodicComplementKernel S) periodicComplementKernel) T =
        if T = S then 1 else 0 := by
  intro S T
  rw [FiniteKernel.apply_mass]
  simp only [periodicComplementKernel, Dist.mass_pointMass]
  rw [Finset.sum_eq_single (fourTwoCompl S)]
  · simp [fourTwoCompl_compl]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The uniform mass at every membership is `1/6`. -/
theorem fourTwo_uniform_mass (S : Membership 4 2) :
    Dist.mass (GSR.uniformDist (Membership 4 2)) S = 1 / 6 := by
  rw [GSR.mass_uniformDist, fourTwo_card]
  norm_num

/-- **O5 — uniform is stationary ("balanced").**  The complement is a
bijection of the membership space, so the uniform law is fixed. -/
theorem periodic_uniform_stationary :
    FiniteKernel.apply (GSR.uniformDist (Membership 4 2)) periodicComplementKernel =
      GSR.uniformDist (Membership 4 2) := by
  ext T
  change Dist.mass (FiniteKernel.apply (GSR.uniformDist (Membership 4 2))
      periodicComplementKernel) T = Dist.mass (GSR.uniformDist (Membership 4 2)) T
  rw [FiniteKernel.apply_mass]
  simp only [fourTwo_uniform_mass, periodicComplementKernel, Dist.mass_pointMass]
  rw [← Finset.mul_sum]
  have hsum : (∑ j : Membership 4 2,
      (if T = fourTwoCompl j then (1 : Rat) else 0)) = 1 := by
    rw [Finset.sum_eq_single (fourTwoCompl T)]
    · simp [fourTwoCompl_compl]
    · intro b _ hb
      have hne : ¬(T = fourTwoCompl b) := by
        intro h
        have h1 : fourTwoCompl T = b := by
          rw [h, fourTwoCompl_compl]
        exact hb h1.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum, mul_one]

/-- **O5 — run keeps a point mass a point mass.**  Each step of the periodic
complement kernel maps the (point-mass) state to another point mass. -/
theorem run_periodic_pointMass (S : Membership 4 2) :
    ∀ t : Nat, ∃ Z : Membership 4 2,
      FiniteKernel.run periodicComplementKernel t (Dist.pointMass S) = Dist.pointMass Z := by
  intro t
  induction t with
  | zero => exact ⟨S, rfl⟩
  | succ t ih =>
      obtain ⟨Z, hZ⟩ := ih
      refine ⟨fourTwoCompl Z, ?_⟩
      rw [FiniteKernel.run_succ, hZ, FiniteKernel.apply_pointMass, periodicComplementKernel]

/-- **O5 — TV never converges.**  From a point mass, the TV distance to the
uniform law is `5/6` at EVERY time `t`: the state is always a point mass
(`run_periodic_pointMass`), and a point mass is at distance `1 - 1/6 = 5/6`
from the uniform law on six memberships.  Stationarity does not imply
convergence — this is the balanced periodic control. -/
theorem periodic_tv_point_mass {S : Membership 4 2} {t : Nat} :
    Dist.tv (Dist.run periodicComplementKernel t (Dist.pointMass S))
        (GSR.uniformDist (Membership 4 2)) = 5 / 6 := by
  obtain ⟨Z, hZ⟩ := run_periodic_pointMass S t
  show Dist.tv (FiniteKernel.run periodicComplementKernel t (Dist.pointMass S))
      (GSR.uniformDist (Membership 4 2)) = 5 / 6
  rw [hZ, Dist.tv_pointMass, fourTwo_uniform_mass]
  norm_num

/-- The exact swap mass: the fiber-count of the one-card cross-pile swap map
`(x, y) ↦ S.erase x ∪ {y}` over pairs `(x, y) ∈ S ×ˢ Sᶜ`, divided by four. -/
def swapMass421 (S T : Membership 4 2) : Rat :=
  ((Finset.filter (fun p : Fin 4 × Fin 4 => S.val.erase p.1 ∪ {p.2} = T.val)
      (S.val ×ˢ S.valᶜ)).card : Rat) / 4

/-- Every row of the exact swap mass function sums to one: the four exchange
pairs `(x, y) ∈ S ×ˢ Sᶜ` each land on a two-element outcome
`S.erase x ∪ {y}`, and the fiber-counts over the six memberships partition the
four pairs, so the row mass is `4/4 = 1`.  Verified by exhaustive computation
over the six memberships. -/
theorem swap_total : ∀ S : Membership 4 2, ∑ T : Membership 4 2, swapMass421 S T = 1 := by
  native_decide

/-- **O5 — the aperiodic contrast kernel.**  The `k=1` one-card cross-pile
swap on `Membership 4 2`: remove one card of the membership, add one card of
the complement; four distinct outcomes, each of mass `1/4`. -/
noncomputable def swapKernel421 : Membership 4 2 → Dist (Membership 4 2) :=
  fun S => Dist.ofFun (swapMass421 S)
    (fun _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
    (swap_total S)

/-- The mass of the swap kernel is the exact swap mass function. -/
theorem swapMass421_mass (S T : Membership 4 2) :
    Dist.mass (swapKernel421 S) T = swapMass421 S T :=
  Dist.mass_ofFun (swapMass421 S) _ _ T

/-- **O5 — aperiodic contrast: the odd cycle.**  The one-card cross-pile swap
contains the 3-cycle `{0,1} → {0,2} → {0,3} → {0,1}` (four outcomes each
`1/4`), so the chain is aperiodic. -/
theorem swap_three_cycle :
    Dist.mass (swapKernel421 (⟨{0, 1}, by decide⟩ : Membership 4 2))
        (⟨{0, 2}, by decide⟩ : Membership 4 2) = 1 / 4 ∧
    Dist.mass (swapKernel421 (⟨{0, 2}, by decide⟩ : Membership 4 2))
        (⟨{0, 3}, by decide⟩ : Membership 4 2) = 1 / 4 ∧
    Dist.mass (swapKernel421 (⟨{0, 3}, by decide⟩ : Membership 4 2))
        (⟨{0, 1}, by decide⟩ : Membership 4 2) = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [swapMass421_mass]
      native_decide

/-- The two-step swap mass is the two-step mixture of the exact mass
function. -/
theorem swap_run_two_mass (S T : Membership 4 2) :
    Dist.mass (FiniteKernel.run swapKernel421 2 (Dist.pointMass S)) T =
      ∑ S' : Membership 4 2, swapMass421 S S' * swapMass421 S' T := by
  have e1 : FiniteKernel.run swapKernel421 1 (Dist.pointMass S) = swapKernel421 S := by
    show FiniteKernel.run swapKernel421 (Nat.succ 0) (Dist.pointMass S) = swapKernel421 S
    rw [FiniteKernel.run_succ]
    show FiniteKernel.apply (FiniteKernel.run swapKernel421 0 (Dist.pointMass S))
        swapKernel421 = swapKernel421 S
    rw [show FiniteKernel.run swapKernel421 0 (Dist.pointMass S)
        = Dist.pointMass S from rfl, FiniteKernel.apply_pointMass]
  have e2 : FiniteKernel.run swapKernel421 2 (Dist.pointMass S) =
      FiniteKernel.apply (swapKernel421 S) swapKernel421 := by
    show FiniteKernel.run swapKernel421 (Nat.succ 1) (Dist.pointMass S) = _
    rw [FiniteKernel.run_succ, e1]
  rw [e2, FiniteKernel.apply_mass]
  refine Finset.sum_congr rfl fun S' _ => ?_
  simp only [swapMass421_mass]

/-- Every two-step swap mass is at least `1/8 = (3/4) * (1/6)`: the positive
minorization constant at power `m = 2`. -/
theorem swap_key :
    ∀ S T : Membership 4 2,
      (3 / 4 : Rat) * (1 / 6 : Rat) ≤
        ∑ S' : Membership 4 2, swapMass421 S S' * swapMass421 S' T := by
  native_decide

/-- **O5 — positive minorization for some power** of the aperiodic contrast
chain, proved BEFORE any spectral constants are sought: at power `m = 2`
every entry of the two-step kernel is at least `1/8`, so `alpha = 3/4`
minorizes the uniform law (`alpha * 1/6 = 1/8`). -/
theorem swap_minorization_some_power :
    ∃ m : Nat, 1 ≤ m ∧ ∃ alpha : Rat, 0 < alpha ∧
      ∀ S T : Membership 4 2,
        alpha * Dist.mass (GSR.uniformDist (Membership 4 2)) T ≤
          Dist.mass (Dist.run swapKernel421 m (Dist.pointMass S)) T := by
  refine ⟨2, by norm_num, 3 / 4, by norm_num, ?_⟩
  intro S T
  show (3 / 4 : Rat) * Dist.mass (GSR.uniformDist (Membership 4 2)) T ≤
      Dist.mass (FiniteKernel.run swapKernel421 2 (Dist.pointMass S)) T
  rw [fourTwo_uniform_mass, swap_run_two_mass]
  exact swap_key S T

end FiniteDeck
end Shufflemath