module

public import Shufflemath.GSR
public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.TotalVariation

-- Only what the results use; the full file is `Earlier/FiniteDeck/UniformTransport.lean`.

@[expose] public section

namespace Shufflemath.FiniteDeck

open Classical

/-!
# G7 arithmetic core — uniform transport between allocation carriers

The G7 changing-capacities arc needs a uniform-law transport theorem across
*different* allocation carriers, and the arithmetic identity that makes it
possible without any ratio of factorials — a **biregular relation**: a
relation with constant outgoing degree and constant incoming degree.  These
are the two generic facts the transfer-allocation kernel is built on:

1. `uniform_transport_of_colsum` — a rectangular stochastic kernel with
   constant column sums transports the uniform law to the uniform law.  No
   symmetry or equal-sized state spaces is assumed.
2. `biregular_count` — the same relation counted once in each direction.  The
   outgoing and incoming degrees of the transfer relation relate the old and
   new allocation space sizes, with no factorials.
-/

/-! ### The transfer kernel — G7 changing-capacities core

Given two distinct piles `i j` of the allocation carrier and a transfer size
`t ≤ n i`, the **transfer** moves an arbitrary `t`-subset `U` of pile `i` —
chosen uniformly — into pile `j`.  The target capacities are
`n' i = n i - t`, `n' j = n j + t`, the rest unchanged, so the total is
preserved.  The row at source `A` is the uniform law over the `t`-subsets of
pile `i` (the **transfer choices**) pushed through the reassignment.  The
different transfer choices give different target allocations, so the
outgoing degree at `A` is the number of transfer choices,
`Nat.choose (n i) t`.
-/

variable {N p : Nat} {n : Fin p → Nat} {i j : Fin p} {t : Nat}

/-- The `i`-th pile of an allocation as a finset of cards. -/
def pileCard (A : Allocation N p n) (i : Fin p) : Finset (Fin N) :=
  Finset.univ.filter (fun x => A.val x = i)

theorem pileCard_card (A : Allocation N p n) (i : Fin p) :
    (pileCard A i).card = n i := A.property i

/-- Two distinct piles of an allocation are disjoint. -/
theorem pileCard_disjoint (A : Allocation N p n) {i j : Fin p} (hij : i ≠ j) :
    Disjoint (pileCard A i) (pileCard A j) := by
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb hab
  simp only [pileCard, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  subst hab
  exact hij (ha.symm.trans hb)

end Shufflemath.FiniteDeck
