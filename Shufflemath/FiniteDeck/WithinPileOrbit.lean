module

public import Shufflemath.FiniteDeck.TwoPile
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Sum

-- Only what the results use; the full file is `Earlier/FiniteDeck/WithinPileOrbit.lean`.

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# The two-pile split `Fin N ≃ Fin m ⊕ Fin (N - m)` — generic `(N, m)`

Generalizes the 50/49 `pileRelabelEquiv` (`Shufflemath/CommanderLocalGSR`) to an
arbitrary `(N, m)` split, the building block for the F5 within-pile orbit action
(`docs/planning/proof-strategies/2026-11-20-deep-structural-hints-for-qwen.md`, §2).
The split is the 99-card `finSumFinEquiv` composed with the value-preserving cast
`Fin (m + (N - m)) ≃ Fin N`, so that left (resp. right) positions map to the `inl`
(resp. `inr`) summand.  `embed_m` (composing `(pl, pr)` through this split) and the
free-orbit F5 theorem build on it next.
-/

/-- Value facts for the project's own position embeddings. -/
theorem leftPosition_val (N m : Nat) (hm : m ≤ N) (i : Fin m) :
    (leftPosition N m hm i).val = i.val := by
  dsimp only [leftPosition, Fin.castLE]

/-- Membership in `leftPositions` is "is a left-pile position": a position is in
  the left-pile set exactly when it is some `leftPosition`. -/
theorem memLeftPositions_iff (N m : Nat) (hm : m ≤ N) (x : Fin N) :
    x ∈ leftPositions N m hm ↔ ∃ i : Fin m, x = leftPosition N m hm i := by
  dsimp only [leftPositions, leftPosition]
  rw [Finset.mem_image]
  constructor
  · intro h
    rcases h with ⟨i, _mem, heq⟩
    use i
    exact heq.symm
  · intro h
    rcases h with ⟨i, heq⟩
    use i
    constructor
    · simp only [Finset.mem_univ]
    · exact heq.symm

/-! ## The within-pile orbit action and its fiber (F5) -/

theorem memLeftPositions_val (N m : Nat) (hm : m ≤ N) (x : Fin N) :
    x ∈ leftPositions N m hm ↔ x.val < m := by
  rw [memLeftPositions_iff]
  constructor
  · rintro ⟨i, heq⟩
    rw [heq]
    simpa [leftPosition_val] using i.isLt
  · intro hx
    have h : leftPosition N m hm ⟨x.val, hx⟩ = x := by
      apply Fin.ext
      simpa only [leftPosition_val]
    exact ⟨⟨x.val, hx⟩, h.symm⟩
