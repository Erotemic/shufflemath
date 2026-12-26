/-
Copyright (c) 2026 Jon Crall.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Shufflemath.Finite
public import Shufflemath.FiniteDeck.TwoPile
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.End

-- Only what the results use; the full file is `Earlier/FiniteDeck/PositionAction.lean`.

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
## The corrected physical round: a state-dependent *action* kernel, not a constant row

The `GSRGate6Telescope.gsrRound99Finite/Ideal` and the WIP `_ProbeGate6Fin2.finiteRound/
idealRound` kernels are **constant rows**: `fun _ => ρ` (a fresh sample from an *absolute*
law `ρ` of position permutations, returned as though it were the new deck).  For any
constant-row kernel `C d = μ`, `run C n (pointMass d) = μ` for every `n ≥ 1` — repeating
it never composes position permutations, so it models *resetting* to a fresh deck, not
*shuffling the current arrangement*.  This is the semantic defect that makes the `hq3`
premise of `gate6_headline_telescope` false for those kernels (2026-11-22 gate-6
assessment, §2: the highest-impact new finding).

The correction is elementary but essential: a **state-independent** noise law on position
permutations induces a **state-dependent** deck-transition kernel.  A deck is an
`Equiv.Perm (Fin N)` (position → card identity); a position permutation `p` *acts on* the
current deck `d` by `Equiv.trans p d` — the card at position `i` is the current deck's
card at `p i`.  This matches the codebase's own convention in `swapPerm_membership_eq`
(`(Equiv.trans (swapPerm) d) l = d (swapFn … l)`): the permutation is the *outer* action
and the deck is the *inner* read.

### The `*`-vs-`trans` orientation (the check the review asks for)

The 2026‑11‑23 strategy doc (§A) fixes the combined permutation of the one-round physical
round as **`h.trans s`** — "Lean `Equiv.trans` applies its left argument first" — and
explicitly warns that "an expression such as `g * s` is NOT an adequate specification
until `Equiv.Perm.mul_apply` has been checked against this equation."

That check is done here, against this Mathlib pin, and the warning is **vindicated**:

* `Equiv.trans f g = g ∘ f` (`Equiv.trans_apply`): the **left** argument `f` is applied
  first, then the right argument `g`.
* `Equiv.Perm` inherits the `Mul` instance of `Perm α`
  (`Algebra/Group/Action/End.lean:68`, `instMul : mul f g := Equiv.trans g f`), so
  **`f * g = g.trans f`**: the **right** argument `g` of `*` is applied first, then the
  left argument `f`.  (There is no `Equiv.Perm.mul_apply`/`mul_def` lemma in this pin —
  the instance is an un-unfoldable def — so the orientation is proved by `Equiv.ext`
  after explicitly rewriting `f * g` to `Equiv.trans g f`; see `perm_mul_eq_trans_flip`.)

So `*` and `trans` are the **same composition with the argument order reversed**:
`f * g = g.trans f` and, dually, `f.trans g = g * f`.  Consequently the review's combined
permutation `h.trans s` (local `h` applied first, then the cross-pile swap `s`) is the
`*`-expression **`s * h`** — *not* `h * s` (which is `s.trans h`, the reverse order).  The
old constant-row code's bug was using `g * s` as an *absolute* deck law instead of
composing it with the current deck, and reading the composition in the wrong order.

This module (2026-11-23 hints, **Checkpoint A**) lands the generic, wall-free core:

* `permutationActionKernel` — the generic state-dependent action kernel:
  `fun d => noise.map (p ↦ p.trans d)`.
* `swapThenLocalKernel` — the one-round action kernel: the within-pile local GSR `g`
  followed by the cross-pile swap `s`, acting on the *current* deck `d`, i.e. the
  combined position permutation `g.trans s`.
* `swap_then_local_apply` — the pointwise orientation: `(g.trans (s.trans d)) i =
  d (s (g i))`.
* `permutationActionKernel_eq_map` — `K d` is definitionally the pushforward of the
  *same* noise through `p ↦ p.trans d` (the "same noise" clause of checkpoint A).
* `permutationActionKernel_identityDeck_sample` — `p.trans (Equiv.refl (Fin N)) = p`,
  the small regression that catches the constant-row error at the identity deck.
* `perm_mul_eq_trans_flip` — **`f * g = g.trans f`**: the `*`-vs-`trans` orientation
  check, proved by `Equiv.ext` + `Equiv.trans_apply`.
* `swap_then_local_matches_star` — the combined permutation `g.trans s` written with the
  codebase `*` is `s * g` (right factor first), the single fact that makes the two
  notations agree on the physical round.

The kernels are **generic in `N`** (no `99`-card `Equiv.Perm (Fin 99)` term is forced), so
they compile wall-free at any size.  Specializing them to `N = 99` for the three-round
Gate 6 headline (2026-11-23 hints, Checkpoints B–F) is the follow-on work.
-/

variable {N : Nat}

/-- **The corrected action kernel.**  A state-independent noise law `noise` on position
    permutations induces a state-dependent deck-transition kernel: the new deck is
    `Equiv.trans p d` for a sample `p ∼ noise` (the card at position `i` is the current
    deck's card at `p i`).  This is the faithful Markov-kernel abstraction of a shuffle
    that *acts on the current arrangement*; it is the opposite of the constant-row
    `fun _ => noise`, which resets the deck to a fresh sample regardless of `d`.  Uses
    only `Dist.map`, not `Fintype (Deck N)`. -/
noncomputable def permutationActionKernel (noise : Dist (Deck N)) :
    FiniteKernel (Deck N) (Deck N) :=
  fun (d : Deck N) => noise.map (fun (p : Deck N) => Equiv.trans p d)

/-! ### Checkpoint A theorems -/

/-- **Pushforward clause.**  `permutationActionKernel noise d` is *definitionally*
    `noise.map (p ↦ p.trans d)`: the pushforward of the *same* state-independent noise
    through the relabeling `p ↦ p.trans d` that depends on the current deck `d`.  This is
    the "K d is the pushforward of the same noise under p ↦ p.trans d" clause of
    checkpoint A, so it closes by `rfl`. -/
theorem permutationActionKernel_eq_map (noise : Dist (Deck N)) (d : Deck N) :
    permutationActionKernel noise d = noise.map (fun (p : Deck N) => Equiv.trans p d) := rfl

/-- **`*`-vs-`trans` orientation (the check the review asks for).**  The codebase group
    composition `*` on `Equiv.Perm` (inherited from `Perm α`,
    `Algebra/Group/Action/End.lean:68`, `instMul : mul f g := Equiv.trans g f`) and
    `Equiv.trans` are the *same* composition with the **argument order reversed**: `*`
    applies its **right** factor first, `trans` applies its **left** factor first.  Hence
    `f * g = g.trans f` (and, dually, `f.trans g = g * f`).  There is no
    `Equiv.Perm.mul_apply`/`mul_def` lemma in this pin — the instance is an un-unfoldable
    def — so `simp` cannot expand `*`; we rewrite `f * g` to `Equiv.trans g f` by `change`
    and finish with `rfl`, i.e. the definition. -/
theorem perm_mul_eq_trans_flip (f g : Deck N) : f * g = g.trans f := by
  change (Equiv.trans g f) = g.trans f
  rfl

end FiniteDeck
end Shufflemath
