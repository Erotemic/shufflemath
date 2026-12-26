module

public import Shufflemath.FiniteDeck.BlockPartition
public import Shufflemath.ReversibleQuotient

-- Only what the results use; the full file is `Earlier/FiniteDeck/HistogramKernel.lean`.

@[expose] public section

namespace Shufflemath.GenericQuotient

/-! The generic reachable-quotient API: for any observation function `f : X → Y`,
the **observable range** is the finite? no — the reachability subtype
`ReachObs f = { y : Y // ∃ x, f x = y }`, carrying a genuine normalized quotient
kernel `quotient f K` over it.  Strong lumpability (`∀ x x', f x = f x' →
(K x).map f = (K x').map f`) yields a genuine, non-scalar kernel whose law is
exactly the pushforward of the raw kernel through `observe`.  All lemmas are
fully general: no Fintype, DecidableEq, Nonempty, or enumeration of the raw
observation type.  -/

/-- Equality of pushforwards can be cancelled using a left inverse, without
point masses or a Fintype instance. -/
theorem cancel_map_leftInverse {X Y : Type*} (g : X → Y) (r : Y → X)
    (hr : Function.LeftInverse r g) (μ ν : Dist X)
    (h : μ.map g = ν.map g) : μ = ν := by
  have hm := congrArg (fun w : Dist Y => w.map r) h
  rw [Convexity.StdSimplex.map_map, Convexity.StdSimplex.map_map] at hm
  have hi : (fun x => r (g x)) = id := funext hr
  rw [hi, Convexity.StdSimplex.map_id, Convexity.StdSimplex.map_id] at hm
  exact hm

/-- Generic commuting-square transport, no finite sums. -/
theorem apply_observation {X Y : Type*} (f : X → Y)
    (K : FiniteKernel X X) (Q : FiniteKernel Y Y)
    (h : FiniteKernel.comp K (FiniteKernel.deterministic f) =
      FiniteKernel.comp (FiniteKernel.deterministic f) Q) (μ : Dist X) :
    (FiniteKernel.apply μ K).map f = FiniteKernel.apply (μ.map f) Q := by
  calc
    _ = FiniteKernel.apply (FiniteKernel.apply μ K) (FiniteKernel.deterministic f) :=
      (GSR.apply_deterministic _ _).symm
    _ = FiniteKernel.apply μ (FiniteKernel.comp K (FiniteKernel.deterministic f)) :=
      FiniteKernel.apply_comp _ _ _
    _ = FiniteKernel.apply μ (FiniteKernel.comp (FiniteKernel.deterministic f) Q) := by rw [h]
    _ = FiniteKernel.apply (FiniteKernel.apply μ (FiniteKernel.deterministic f)) Q :=
      (FiniteKernel.apply_comp _ _ _).symm
    _ = _ := by rw [GSR.apply_deterministic]

end Shufflemath.GenericQuotient
namespace Shufflemath.GenericPairObservation

/-! Generic pair-observation laws: the law of a pair of independent uniform
draws depends only on the fiber counts of the two coordinate maps.  These are
the pair-reparametrization tools behind the strong-lumpability argument. -/

variable {X Y Z : Type*} [Fintype X] [Nonempty X] [DecidableEq X] [DecidableEq Y]

end Shufflemath.GenericPairObservation
namespace Shufflemath.FiniteDeck

/-! The signed histogram on the allocation carrier and its strong lumpability
under the uniform-transposition kernel.  The signed form is what makes the
update identity underflow-free; it is not itself the state carrier. -/

variable {N p c : Nat} {n : Fin p → Nat}

end Shufflemath.FiniteDeck
