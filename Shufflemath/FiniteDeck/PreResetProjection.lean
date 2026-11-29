module

public import Shufflemath.FiniteDeck.Redistribution
public import Shufflemath.FiberDisintegration

@[expose] public section

/-!
# Pre-cut projection: the projected pre-cut error (L5)

The L5 deliverable of the November 28 literature-informed handoff (companion F,
"Sharper pre-cut certificates"): for a deterministic cut `D` followed by the
ideal destination fiber reset `H_Q`, the post-reset ordered output depends on
the pre-cut kernel `F` only through the destination allocation of the
pullback — the projected pre-cut error is the TV of the two destination-
allocation laws, exactly (no inequality, no fudge).

The identity is the fiber-lift TV isometry (`tv_fiber_lift`) applied with the
destination observation `obsAlloc Q hQ`: both post-reset laws are exact uniform
fiber lifts of their coarse destination-allocation laws, so their deck-level
TV equals the coarse TV.

This is deliberately an unconditional structural fact — the F.1 guide's
"preserving source piles" condition is needed for the *interpretation* (a
pre-cut kernel as a source-pile-preserving phase), not for the isometry.
The projected error is a strictly tighter sufficient bound than the full
pre-row TV: the latter is merely a bound on the deck-level pre-cut law, of
which the post-reset law is a pushforward-then-fiber-lift.
-/

namespace Shufflemath.FiniteDeck

open Classical

variable {N p q : Nat}

/-- The **ideal pre-reset kernel** `H_P`: from any deck, apply the uniform
fiber law over the source-partition fiber of that deck's source allocation.
This is the deterministic-start version of the ideal pre-reset phase. -/
noncomputable def idealPreResetKernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    FiniteKernel (Deck N) (Deck N) :=
  fun e => FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)
    (obsAlloc P hP e)

/-- The pre-cut destination-allocation law for an arbitrary pre-cut kernel `F`:
start at the deterministic deck `d`, apply `F`, cut by `D`, and observe the
destination partition. -/
noncomputable def preResetDestAllocLaw (P : Fin p → Finset (Fin N)) (_hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (F : FiniteKernel (Deck N) (Deck N)) (d D : Deck N) :
    Dist (Allocation N q (fun j => (Q j).card)) :=
  (FiniteKernel.apply (Dist.pointMass d) F).map
    (fun e => obsAlloc Q hQ (D.trans e))

/-- The post-reset destination law for an arbitrary pre-cut kernel `F`: apply
`F`, cut deterministically by `D`, and apply the ideal destination fiber law. -/
noncomputable def postResetWithLaw (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (F : FiniteKernel (Deck N) (Deck N)) (d D : Deck N) :
    Dist (Deck N) :=
  FiniteKernel.apply (preResetDestAllocLaw P hP Q hQ F d D)
    (FiberDisintegration.fiberLaw (obsAlloc Q hQ) (obsAlloc_surj Q hQ))

/-- The ideal pre-cut kernel realizes the existing ideal pre-reset law: pushing
the ideal pre-reset law through `D` and the destination observation gives
exactly the `precutDestAllocLaw` of the ideal protocol. -/
theorem preResetDestAllocLaw_ideal_kernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    preResetDestAllocLaw P hP Q hQ (idealPreResetKernel P hP) d D =
      precutDestAllocLaw P hP Q hQ d D := by
  simp only [preResetDestAllocLaw, idealPreResetKernel, FiniteKernel.apply_pointMass]
  rfl

/-- The ideal pre-cut kernel yields the existing post-reset law. -/
theorem postResetWithLaw_ideal_kernel (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    postResetWithLaw P hP Q hQ (idealPreResetKernel P hP) d D =
      postResetLaw P hP Q hQ d D := by
  rw [postResetWithLaw, preResetDestAllocLaw_ideal_kernel]
  rfl

/-- **F.1 projected pre-cut error identity**: the post-reset deck law of
`F ; D ; H_Q` depends on `F` only through the pre-cut destination-allocation
law — the deck-level TV against the ideal protocol is exactly the
allocation-level TV:
`TV(apply (preResetDestAllocLaw F) (fiberLaw obsAlloc Q), postResetLaw) =
  TV(preResetDestAllocLaw F, precutDestAllocLaw)`.

The right-hand side is the projected pre-cut error — the only thing the
post-reset output can feel about the pre-cut kernel (the ordered output is
fixed by the destination fiber law). -/
theorem postResetWithLaw_tv_eq_preResetDestAllocLaw_tv
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (F : FiniteKernel (Deck N) (Deck N)) (d D : Deck N) :
    Dist.tv (postResetWithLaw P hP Q hQ F d D) (postResetLaw P hP Q hQ d D) =
      Dist.tv (preResetDestAllocLaw P hP Q hQ F d D)
        (precutDestAllocLaw P hP Q hQ d D) :=
  FiberDisintegration.tv_fiber_lift (obsAlloc Q hQ) (obsAlloc_surj Q hQ) _ _

/-- **The projected error is a sufficient bound for the full pre-cut error**:
the post-reset deck-level TV (equal to the projected destination-allocation
TV) is at most the deck-level TV of the two pre-cut kernel laws — pushing the
two pre-cut laws through the deterministic cut + observation can only contract
the TV.  This is the formal statement of "the projected bound can be much
smaller". -/
theorem tv_postResetWithLaw_le_fullPreReset_tv
    (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q)
    (F : FiniteKernel (Deck N) (Deck N)) (d D : Deck N) :
    Dist.tv (postResetWithLaw P hP Q hQ F d D) (postResetLaw P hP Q hQ d D) ≤
      Dist.tv (FiniteKernel.apply (Dist.pointMass d) F)
        (FiniteKernel.apply (Dist.pointMass d) (idealPreResetKernel P hP)) := by
  rw [postResetWithLaw_tv_eq_preResetDestAllocLaw_tv]
  have hideal : precutDestAllocLaw P hP Q hQ d D =
      (FiniteKernel.apply (Dist.pointMass d) (idealPreResetKernel P hP)).map
        (fun e => obsAlloc Q hQ (D.trans e)) := by
    rw [← preResetDestAllocLaw_ideal_kernel]
    rfl
  rw [hideal]
  unfold preResetDestAllocLaw
  exact Dist.tv_map_contraction _ _ _

/-- The ideal pre-cut kernel realizes the zero-error sanity case: the
post-reset law is exactly the ideal protocol's, so the projected error is zero. -/
theorem postResetWithLaw_ideal_tv_eq_zero (P : Fin p → Finset (Fin N)) (hP : IsPartition P)
    (Q : Fin q → Finset (Fin N)) (hQ : IsPartition Q) (d D : Deck N) :
    Dist.tv (postResetWithLaw P hP Q hQ (idealPreResetKernel P hP) d D)
      (postResetLaw P hP Q hQ d D) = 0 := by
  rw [postResetWithLaw_ideal_kernel]
  exact Dist.tv_self _

end Shufflemath.FiniteDeck
