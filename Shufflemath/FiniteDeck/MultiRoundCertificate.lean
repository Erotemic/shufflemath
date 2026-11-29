module

public import Shufflemath.FiniteDeck.Redistribution

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace MultiRound

/-!
# Fixed-cut multi-round certificate (two rounds)

This module lands the fixed-cut **multi-round** composition of the D.5
repeated-cut protocol (`docs/planning/proof-strategies/2026-11-28-D-redistribution-by-cell-fibers.md`,
section D.5): two rounds, each "source pre-reset → deterministic cut →
destination final reset", composed in sequence.  The single-round
identities live in `FiniteDeck.Redistribution` (`postResetLaw_tv_eq_
precutDestAllocLaw_tv` — membership TV equals full ideal TV at the
identity start/end of the round); this module extends them to the composed
two-round protocol.

The key design point is the state-dependent fiber-uniform lift: each
round's pre-reset / final-reset kernels are the *uniform law over the fiber of
the current state's observation* (not of a fixed allocation), so the lift
identity is preserved exactly (`stateFiberLaw_tv_eq_marginal_tv` in
`FiberDisintegration`).  The two-round certificate is then:

* the two-round composed law (`twoRoundLaw`) and its pre-final-reset law
  (`twoRoundPreResetLaw`);
* the composition bridge (`twoRoundLaw_eq_destReset_apply`) — round 2 is the
  destination final-reset pushforward of the pre-final-reset law;
* the **two-round membership TV identity** (`twoRoundLaw_tv_eq_preReset_membership_tv`) —
  the composed protocol's TV to the uniform deck equals the membership TV of
  its pre-final-reset law — the exact two-round analogue of
  `postResetLaw_tv_eq_precutDestAllocLaw_tv`;
* the **two-round projection lower bound** (`twoRoundLaw_tv_ge_projection`) —
  the composed law's TV from the uniform deck is at least its
  destination-allocation projection's TV to the uniform allocation law
  (data processing, `Dist.tv_map_contraction`);
* the **two-round triangle bound** (`twoRoundLaw_tv_le_one_add_round2`) —
  the composed law's TV to the uniform deck is at most the single-round
  ideal error plus the round-2 perturbation budget (the composed law differs
  from the round-1 law by the round-2 leg; realized when the round-2 kernel
  is δ-close to the identity, via `apply_tv_of_row_bound`).

The same composition is then lifted to the **general n-round certificate**
(`nRoundLaw` / `nRoundPreResetLaw`, `nRoundLaw_eq_destReset_apply`,
`nRoundLaw_tv_eq_preReset_membership_tv`, `nRoundLaw_tv_ge_projection`,
`nRoundLaw_tv_le_one_add_nround`) — round 1 is the single-round composed
law; each further round re-applies the round-2 kernel.  The n-round TV
identity, projection lower bound and triangle bound hold for arbitrary
starters and deterministic pullbacks by the same state-dependent lift and
data-processing arguments.

All statements are at the fully general level (arbitrary source/destination
partitions, deterministic pullback, any start deck) — the fixed-k two-pile
case is the instantiation `twoRoundLaw` with `twoPilePartition` and
`twoPileSwap`.
-/

open Classical
open Shufflemath.FiberDisintegration

variable {N p q : Nat}

/-- The state-dependent source pre-reset kernel — at each state `x`, the
uniform law over the source fiber of the current state (the fiber of the
source observation at `x`). -/
noncomputable def sourcePreResetKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Deck N) (Deck N) :=
  fun x => fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP) (obsAlloc P hP x)

/-- The deterministic fixed-cut kernel — at any state `x`, the post-cut deck
`D.trans x`. -/
noncomputable def cutKernel (D : Deck N) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.deterministic (fun x => D.trans x)

/-- The state-dependent destination final-reset kernel — at each state `z`,
the uniform law over the destination fiber of the current state. -/
noncomputable def destResetKernel (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) :
    FiniteKernel (Deck N) (Deck N) :=
  fun z => fiberLaw (obsAlloc Q hQ) (obsAlloc_surj Q hQ) (obsAlloc Q hQ z)

/-- The round-2 kernel of the fixed-cut multi-round protocol — source pre-reset,
deterministic cut, destination final reset, as one composed kernel. -/
noncomputable def round2Kernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (D : Deck N) :
    FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp (sourcePreResetKernel P hP)
    (FiniteKernel.comp (cutKernel D) (destResetKernel Q hQ))

/-- The round-2 pre-final-reset composition — source pre-reset, deterministic
cut (before the destination final reset). -/
noncomputable def round2PreResetKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (D : Deck N) :
    FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp (sourcePreResetKernel P hP) (cutKernel D)

/-- The **two-round fixed-cut protocol**: round 1 is the single-round composed
law (`postResetLaw` — source pre-reset, cut, destination final reset over the
source fiber of the start); round 2 applies the same structure to the
round-1 state law (source pre-reset, the same deterministic cut, destination
final reset). -/
noncomputable def twoRoundLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist (Deck N) :=
  FiniteKernel.apply (postResetLaw P hP Q hQ d D)
    (round2Kernel P hP Q hQ D)

/-- The pre-final-reset law of the two-round protocol — the round-2 state law
after the round-2 source pre-reset and the deterministic cut, but before the
round-2 destination final reset. -/
noncomputable def twoRoundPreResetLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist (Deck N) :=
  FiniteKernel.apply (postResetLaw P hP Q hQ d D)
    (round2PreResetKernel P hP Q hQ D)

/-- **The two-round composition bridge**: round 2 is the destination final-reset
pushforward of the pre-final-reset law. -/
theorem twoRoundLaw_eq_destReset_apply (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    twoRoundLaw P hP Q hQ d D =
      FiniteKernel.apply (twoRoundPreResetLaw P hP Q hQ d D) (destResetKernel Q hQ) := by
  classical
  unfold twoRoundLaw twoRoundPreResetLaw round2Kernel round2PreResetKernel
  rw [← FiniteKernel.comp_assoc, FiniteKernel.apply_comp]

/-- **The two-round membership TV identity**: the two-round fixed-cut protocol's
TV to the uniform deck equals the membership TV of its pre-final-reset law —
the two-round analogue of `postResetLaw_tv_eq_precutDestAllocLaw_tv`.  The
identity holds for *any* start deck `d` and *any* deterministic pullback `D`;
for the fixed-`k` two-pile instantiation, `D = twoPileSwap N m k hm hk0 hk1`
and `d = Equiv.refl (Fin N)`. -/
theorem twoRoundLaw_tv_eq_preReset_membership_tv (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv (twoRoundLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) =
      Dist.tv ((twoRoundPreResetLaw P hP Q hQ d D).map (obsAlloc Q hQ)) (marginalLaw (obsAlloc Q hQ)) := by
  classical
  rw [twoRoundLaw_eq_destReset_apply]
  exact stateFiberLaw_tv_eq_marginal_tv (obsAlloc Q hQ) (obsAlloc_surj Q hQ)
    (twoRoundPreResetLaw P hP Q hQ d D)

/-- **The two-round projection lower bound**: the actual two-round law is at
TV at least the TV of its destination-allocation projection to the uniform
allocation law (data processing — pushing two laws through the same
deterministic map cannot increase their total variation).  The projection is
`obsAlloc Q hQ`, the round-2 destination observation; the uniform allocation
law is the pushforward of the uniform deck through the same observation. -/
theorem twoRoundLaw_tv_ge_projection (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv ((twoRoundLaw P hP Q hQ d D).map (obsAlloc Q hQ))
        (uniformAlloc (sum_card_isPartition Q hQ)) ≤
      Dist.tv (twoRoundLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) := by
  classical
  have h1 := Dist.tv_map_contraction (twoRoundLaw P hP Q hQ d D)
    (GSR.uniformDist (Deck N)) (obsAlloc Q hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition Q hQ] at h1
  exact h1

/-- **The two-round triangle bound**: the composed two-round law is at TV at
most the single-round ideal leg plus the TV of the round-2 perturbation —
the composed law differs from the round-1 law by the round-2 leg.  For the
identity start with the same deterministic cut, this says the two-round
protocol's full error is bounded by the round-1 ideal error plus the
round-2 perturbation budget. -/
theorem twoRoundLaw_tv_le_one_add_round2 (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N)
    (δ : Rat) (hδ : ∀ x : Deck N,
      Dist.tv (round2Kernel P hP Q hQ D x) (Dist.pointMass x) ≤ δ) :
    Dist.tv (twoRoundLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) ≤
      δ + Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) := by
  have hstep : Dist.tv (twoRoundLaw P hP Q hQ d D) (postResetLaw P hP Q hQ d D) ≤ δ := by
    have h1 := apply_tv_of_row_bound
        (round2Kernel P hP Q hQ D)
        (FiniteKernel.identity)
        (postResetLaw P hP Q hQ d D)
        δ
        (fun x => hδ x)
    rwa [FiniteKernel.apply_id_left] at h1
  have htri := Dist.tv_triangle (twoRoundLaw P hP Q hQ d D)
    (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N))
  exact le_trans htri (add_le_add_left hstep _)

/-! ## The general n-round fixed-cut certificate -/

/-- The n-round fixed-cut protocol law — round 1 is the single-round composed
law (`postResetLaw`); each additional `k` rounds re-apply the round-2 kernel
(source pre-reset, deterministic cut, destination final reset). -/
noncomputable def nRoundLaw (n : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist (Deck N) :=
  match n with
  | 0 => postResetLaw P hP Q hQ d D
  | k + 1 => FiniteKernel.apply (nRoundLaw k P hP Q hQ d D) (round2Kernel P hP Q hQ D)

/-- The pre-final-reset law of the n-round protocol — the law after the
round-`n+1` source pre-reset and the deterministic cut, but before the
round-`n+1` destination final reset. -/
noncomputable def nRoundPreResetLaw (n : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist (Deck N) :=
  match n with
  | 0 => postResetLaw P hP Q hQ d D
  | k + 1 => FiniteKernel.apply (nRoundLaw k P hP Q hQ d D) (round2PreResetKernel P hP Q hQ D)

/-- **The general n-round composition bridge**: for every `n`, the `(n+1)`-round
protocol law is the destination final-reset pushforward of its pre-final-reset law. -/
theorem nRoundLaw_eq_destReset_apply (n : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    nRoundLaw (n + 1) P hP Q hQ d D =
      FiniteKernel.apply (nRoundPreResetLaw (n + 1) P hP Q hQ d D) (destResetKernel Q hQ) := by
  classical
  unfold nRoundLaw nRoundPreResetLaw round2Kernel round2PreResetKernel
  rw [← FiniteKernel.comp_assoc, FiniteKernel.apply_comp]

/-- **The general n-round membership TV identity**: the composed `n`-round protocol's
TV to the uniform deck equals the membership TV of its pre-final-reset law. -/
theorem nRoundLaw_tv_eq_preReset_membership_tv (n : Nat) (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv (nRoundLaw (n + 1) P hP Q hQ d D) (GSR.uniformDist (Deck N)) =
      Dist.tv ((nRoundPreResetLaw (n + 1) P hP Q hQ d D).map (obsAlloc Q hQ))
        (marginalLaw (obsAlloc Q hQ)) := by
  classical
  rw [nRoundLaw_eq_destReset_apply]
  exact stateFiberLaw_tv_eq_marginal_tv (obsAlloc Q hQ) (obsAlloc_surj Q hQ)
    (nRoundPreResetLaw (n + 1) P hP Q hQ d D)

/-- **The general n-round projection lower bound**: the composed n-round law's TV from
the uniform deck is at least its destination-allocation projection's TV to the
uniform allocation law. -/
theorem nRoundLaw_tv_ge_projection (n : Nat) (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv ((nRoundLaw n P hP Q hQ d D).map (obsAlloc Q hQ))
        (uniformAlloc (sum_card_isPartition Q hQ)) ≤
      Dist.tv (nRoundLaw n P hP Q hQ d D) (GSR.uniformDist (Deck N)) := by
  classical
  have h1 := Dist.tv_map_contraction (nRoundLaw n P hP Q hQ d D)
    (GSR.uniformDist (Deck N)) (obsAlloc Q hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition Q hQ] at h1
  exact h1

/-- **The general n-round triangle bound**: the `n`-round composed law's TV to the
uniform deck is at most the single-round ideal error plus the `n` round-2 perturbation
budgets (the composed law differs from the round-1 law across the `n` round-2 legs).
For row-bound round-2 kernels, each round contributes at most `δ`. -/
theorem nRoundLaw_tv_le_one_add_nround (n : Nat) (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N)
    (δ : Rat) (hδ : ∀ x : Deck N,
      Dist.tv (round2Kernel P hP Q hQ D x) (Dist.pointMass x) ≤ δ) :
    Dist.tv (nRoundLaw n P hP Q hQ d D) (GSR.uniformDist (Deck N)) ≤
      (n : Rat) * δ + Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) := by
  induction n with
  | zero =>
    have hgoal : Dist.tv (nRoundLaw 0 P hP Q hQ d D) (GSR.uniformDist (Deck N)) =
        Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) := rfl
    rw [hgoal]
    simp
  | succ k ih =>
    have hstep : Dist.tv (nRoundLaw (k + 1) P hP Q hQ d D) (nRoundLaw k P hP Q hQ d D) ≤ δ := by
      have h1 := apply_tv_of_row_bound
          (round2Kernel P hP Q hQ D)
          (FiniteKernel.identity)
          (nRoundLaw k P hP Q hQ d D)
          δ
          (fun x => hδ x)
      rwa [FiniteKernel.apply_id_left] at h1
    have htri := Dist.tv_triangle (nRoundLaw (k + 1) P hP Q hQ d D)
      (nRoundLaw k P hP Q hQ d D) (GSR.uniformDist (Deck N))
    have h2 := le_trans htri (add_le_add_left hstep _)
    have h3 := add_le_add_right ih (δ)
    have hgoal : Dist.tv (nRoundLaw (k + 1) P hP Q hQ d D) (GSR.uniformDist (Deck N)) ≤
        δ + ((k : Rat) * δ + Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N))) :=
      le_trans h2 (add_le_add_right ih _)
    have hring : (δ + ((k : Rat) * δ + Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)))) =
        ((k + 1 : Nat) : Rat) * δ + Dist.tv (postResetLaw P hP Q hQ d D) (GSR.uniformDist (Deck N)) := by
      push_cast; ring
    rwa [hring] at hgoal

end MultiRound
end FiniteDeck
end Shufflemath
