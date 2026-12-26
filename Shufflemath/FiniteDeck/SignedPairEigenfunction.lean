module

public import Shufflemath.FiniteDeck.BLRefinement

-- Only what the results use; the full file is `Earlier/FiniteDeck/SignedPairEigenfunction.lean`.

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

open BernoulliLaplaceGeneral

/-!
# Signed-pair eigenfunctions meet the subset-exchange kernel

This module begins the proof of the microscopic eigenfunction identity of the
strategy guide §2.1: for `P = subsetExchangeMembershipKernel p` and the signed
mode `F_j`,

```
applyFn P F_j S = blEigenvalue p.N p.m p.k j * F_j S .
```

The first step is the *unsplit-pair cancellation* (Case 1): when some selected
pair is not split in `S`, the pair transposition `σ = swap (pairA i) (pairB i)`
fixes `S`, preserves the kernel row, and negates `F_j` at every destination.
Reindexing the finite expectation along the induced equivalence on
`Membership N m` then shows the expectation equals its negative, hence vanishes.

The building blocks here are the equivalence on `Membership N m` induced by a
card permutation, and the fact that a pair transposition fixes an unsplit
membership.
-/

/-- The equivalence on `Membership N m` induced by a permutation `σ` of the
cards: a membership is carried to the image of its card set under `σ`.  Since
`σ` is a bijection the image has the same cardinality, so the subtype is
preserved. -/
def membershipPermEquiv (N m : Nat) (σ : Equiv.Perm (Fin N)) :
    Membership N m ≃ Membership N m where
  toFun S := ⟨S.1.image σ, (Finset.card_image_of_injective S.1 σ.injective).trans S.2⟩
  invFun S := ⟨S.1.image σ.symm, (Finset.card_image_of_injective S.1 σ.symm.injective).trans S.2⟩
  left_inv S := Subtype.ext (by
    show (S.1.image σ).image σ.symm = S.1
    have hcomp : (σ.symm ∘ σ : Fin N → Fin N) = id := by
      funext x
      exact Equiv.symm_apply_apply σ x
    rw [Finset.image_image, hcomp, Finset.image_id])
  right_inv S := Subtype.ext (by
    show (S.1.image σ.symm).image σ = S.1
    have hcomp : (σ ∘ σ.symm : Fin N → Fin N) = id := by
      funext x
      exact Equiv.apply_symm_apply σ x
    rw [Finset.image_image, hcomp, Finset.image_id])

/-- The underlying card set of `membershipPermEquiv` applied to `S` is the image
of `S.1` under `σ`. -/
@[simp] theorem membershipPermEquiv_toFun_val (N m : Nat) (σ : Equiv.Perm (Fin N))
    (S : Membership N m) :
    (membershipPermEquiv N m σ S).1 = S.1.image σ := rfl

end FiniteDeck
end Shufflemath
