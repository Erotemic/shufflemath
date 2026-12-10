import Shufflemath.FiniteDeck.BalancedPeriodic
import Shufflemath.GSR
import Shufflemath.TotalVariation

open Shufflemath
open Shufflemath.FiniteDeck

/-!
# Typed acceptance consumer — obligation O5: compiled balanced periodic
# control

Binding obligation (goal `20261207162023`-lineage work order: "Prove the
explicit Commander gap and the balanced periodic control"; ledger
`final-repository-acceptance.md` §2.2-2.4 residue; strategy
`2026-11-20-deep-structural-hints-for-qwen.md` line 411).  This consumer
**fails to compile against the current implementation** (the production module
`Shufflemath.FiniteDeck.BalancedPeriodic` does not exist yet).

Contract (strategy, verbatim): *"a stationary uniform law does not imply
convergence. Example: `N=4,m=2,k=2`; a full exchange deterministically
complements the membership, creating disconnected two-cycles on the membership
space. For general connectivity, allow a positive-probability **one-card
cross-pile swap**, and add laziness for aperiodicity; the resulting subset
chain connects any two fixed-capacity memberships by replacing misplaced cards
one at a time. Prove a positive minorization for some power before seeking
spectral constants."*

Pins:

* `k=2` full exchange on `Membership 4 2` = deterministic membership
  complement → disconnected two-cycles; uniform stationary ("balanced");
  two-step identity; TV from a point mass `= 5/6` at EVERY time (never
  converges — the control's whole point);
* `k=1` one-card cross-pile swap contrast: four outcomes each `1/4`; the
  transition graph contains the odd cycle `{0,1} → {0,2} → {0,3} → {0,1}`
  (aperiodic); a positive minorization holds for some power.
-/

section Contract

/-- Concrete two-subsets of `Fin 4` for the cycle pins. -/
def s01 : Membership 4 2 := ⟨{0, 1}, by decide⟩
def s02 : Membership 4 2 := ⟨{0, 2}, by decide⟩
def s03 : Membership 4 2 := ⟨{0, 3}, by decide⟩

/-- **O5 — the periodic kernel is the deterministic complement.**  The `k=2`
full exchange maps every membership to its complement with mass one. -/
theorem c_periodic_deterministic (S : Membership 4 2) :
    Dist.mass (periodicComplementKernel S) (fourTwoCompl S) = 1 ∧
    ∀ T : Membership 4 2, T ≠ fourTwoCompl S →
      Dist.mass (periodicComplementKernel S) T = 0 :=
  periodic_deterministic

/-- **O5 — two-step identity.**  Complementing twice is the identity: the
chain lives on disconnected two-cycles. -/
theorem c_periodic_two_step :
    ∀ S T : Membership 4 2,
      Dist.mass (FiniteKernel.apply (periodicComplementKernel S) periodicComplementKernel) T =
        if T = S then 1 else 0 :=
  periodic_two_step

/-- **O5 — uniform is stationary ("balanced").** -/
theorem c_periodic_uniform_stationary :
    FiniteKernel.apply (GSR.uniformDist (Membership 4 2)) periodicComplementKernel =
      GSR.uniformDist (Membership 4 2) :=
  periodic_uniform_stationary

/-- **O5 — TV never converges.**  From a point mass, the TV distance to the
uniform is `5/6` at EVERY time `t` (stationarity does not imply convergence —
the balanced periodic control). -/
theorem c_periodic_tv_point_mass (S : Membership 4 2) (t : Nat) :
    Dist.tv (Dist.run periodicComplementKernel t (Dist.pointMass S))
        (GSR.uniformDist (Membership 4 2)) = 5 / 6 :=
  periodic_tv_point_mass

/-- **O5 — aperiodic contrast: the odd cycle.**  The one-card cross-pile
swap (`k=1`, four outcomes each `1/4`) contains the 3-cycle
`{0,1} → {0,2} → {0,3} → {0,1}`, so the chain is aperiodic. -/
theorem c_swap_three_cycle :
    Dist.mass (swapKernel421 s01) s02 = 1 / 4 ∧
    Dist.mass (swapKernel421 s02) s03 = 1 / 4 ∧
    Dist.mass (swapKernel421 s03) s01 = 1 / 4 :=
  swap_three_cycle

/-- **O5 — positive minorization for some power** of the aperiodic contrast
chain (proved BEFORE any spectral constants are sought). -/
theorem c_swap_minorization_some_power :
    ∃ m : Nat, 1 ≤ m ∧ ∃ alpha : Rat, 0 < alpha ∧
      ∀ S T : Membership 4 2,
        alpha * Dist.mass (GSR.uniformDist (Membership 4 2)) T ≤
          Dist.mass (Dist.run swapKernel421 m (Dist.pointMass S)) T :=
  swap_minorization_some_power

end Contract