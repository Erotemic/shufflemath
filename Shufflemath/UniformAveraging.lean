module

public import Mathlib.Tactic

public import Mathlib.Data.Fintype.Perm

public import Shufflemath.TotalVariation

public import Shufflemath.GSR

public import Shufflemath.FiniteDeck.UniformComponent

/-!
# Uniform averaging against a stationary law (§D2 coupling track)

The averaging step of the pair-coupling certificate in
`docs/planning/proof-strategies/2026-12-15-human-time-planner.md` §D1/§D2:
the distance from a *single-start* law to the uniform law is at most the
uniform average of the pairwise distances of the `t`-step laws started from
every deck.  The three ingredients:

* `Dist.tv_apply_le_sum`: mixture convexity with the reference in the *first*
  slot, `tv ref (apply μ K) ≤ ∑ s, μ s * tv ref (K s)` — the mirror of
  `TotalVariation.mixtureTV_le` (which bounds `tv (apply μ K) ref`).
* `FiniteKernel.apply_compPow_eq_of_stationary`: stationarity iterates,
  `apply ν K = ν → apply ν (compPow K n) = ν`.
* `tv_run_pointMass_le_sum_avg`: the averaging step itself, obtained by
  rewriting `ν = apply ν (compPow K t)` (stationarity), applying convexity,
  and identifying `compPow K t y = run K t (pointMass y)` via
  `run_compPow` and `apply_pointMass`.

`tv_run_pointMass_le_avg_uniform` specializes the mixture weights to
`GSR.uniformDist` (mass `1 / card α` per point), and
`FiniteDeck.aShuffleKernel_tv_run_pointMass_le_avg` instantiates everything
at the fair a-shuffle kernel on `Deck N`, with `card (Deck N) = N!`.

Combined with the transposition chain (`TranspositionDistance`) and the
one-transposition coupling inequality, this yields
`TV(δ_d H_seq, U) ≤ min (1, (N-1) * s)` once the per-step bound `s` is
established for decks one transposition apart.
-/

@[expose] public section

namespace Shufflemath

namespace Dist

variable {σ β : Type*} [Fintype σ] [Fintype β] [DecidableEq σ] [DecidableEq β]

/-- **Mixture convexity, reference in the first slot.**  The mirror of
`mixtureTV_le`: pushing `μ` through `K` and comparing to a fixed reference is
bounded by the `μ`-weighted average of the componentwise distances. -/
theorem tv_apply_le_sum (ref : Dist β) (μ : Dist σ) (K : σ → Dist β) :
    Dist.tv ref (FiniteKernel.apply μ K)
      ≤ ∑ s : σ, Dist.mass μ s * Dist.tv ref (K s) := by
  have key : ∀ (p q : Dist β), tvFinsupp p q = Dist.tv q p := fun p q =>
    ((tv_eq_tvFinsupp p q).symm).trans (Dist.tv_comm p q)
  calc Dist.tv ref (FiniteKernel.apply μ K)
      = tvFinsupp (FiniteKernel.apply μ K) ref := (key _ _).symm
    _ ≤ ∑ s : σ, Dist.mass μ s * tvFinsupp (K s) ref :=
        mixtureTV_le μ K ref Finset.univ (Finset.subset_univ _)
    _ = ∑ s : σ, Dist.mass μ s * Dist.tv ref (K s) :=
        Finset.sum_congr rfl (fun s _ => by rw [key])

end Dist

namespace FiniteKernel

variable {α : Type*}

/-- **Stationarity iterates.**  A law stationary for `K` is stationary for
every power `compPow K n`. -/
theorem apply_compPow_eq_of_stationary (K : FiniteKernel α α) (ν : Dist α)
    (h : apply ν K = ν) : ∀ (n : Nat), apply ν (compPow K n) = ν := by
  intro n
  induction n with
  | zero =>
    rw [compPow_zero]
    exact apply_id_left ν
  | succ n ih =>
    rw [compPow_succ, ← apply_comp, ih, h]

end FiniteKernel

/-- **The averaging step.**  For any kernel `K` and any law `ν` stationary
for `K`, the `t`-step law started at a point mass `x` is no further from `ν`
than the `ν`-weighted average, over all start points `y`, of the distances
between the `t`-step laws started at `x` and at `y`.  (The uniform law is
stationary for every position-permutation kernel, so this is the step that
turns pairwise coupling estimates into a bound against `U`.) -/
theorem tv_run_pointMass_le_sum_avg {α : Type*} [Fintype α] [DecidableEq α]
    (K : FiniteKernel α α) (ν : Dist α) (x : α) (t : Nat)
    (hstat : FiniteKernel.apply ν K = ν) :
    Dist.tv (FiniteKernel.run K t (Dist.pointMass x)) ν
      ≤ ∑ y : α, Dist.mass ν y *
          Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) := by
  have hrun (y : α) : FiniteKernel.run K t (Dist.pointMass y)
      = (FiniteKernel.compPow K t) y := by
    rw [FiniteKernel.run_compPow, FiniteKernel.apply_pointMass]
  have hstatpow : FiniteKernel.apply ν (FiniteKernel.compPow K t) = ν :=
    FiniteKernel.apply_compPow_eq_of_stationary K ν hstat t
  calc Dist.tv (FiniteKernel.run K t (Dist.pointMass x)) ν
      = Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
          (FiniteKernel.apply ν (FiniteKernel.compPow K t)) := by rw [hstatpow]
    _ ≤ ∑ y : α, Dist.mass ν y *
          Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            ((FiniteKernel.compPow K t) y) :=
        Dist.tv_apply_le_sum _ ν (FiniteKernel.compPow K t)
    _ = ∑ y : α, Dist.mass ν y *
          Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) :=
        Finset.sum_congr rfl (fun y _ => by rw [hrun y])

/-- **Averaging against the uniform law.**  Specialization of the averaging
step with `ν = GSR.uniformDist α`, whose point masses are all
`1 / Fintype.card α`: the bound becomes the plain average of the pairwise
distances over all start points. -/
theorem tv_run_pointMass_le_avg_uniform {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (K : FiniteKernel α α) (x : α) (t : Nat)
    (hstat : FiniteKernel.apply (GSR.uniformDist α) K = GSR.uniformDist α) :
    Dist.tv (FiniteKernel.run K t (Dist.pointMass x)) (GSR.uniformDist α)
      ≤ (Fintype.card α : Rat)⁻¹ *
          ∑ y : α, Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) := by
  have h1 := tv_run_pointMass_le_sum_avg K (GSR.uniformDist α) x t hstat
  have h2 : ∑ y : α, Dist.mass (GSR.uniformDist α) y *
        Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
          (FiniteKernel.run K t (Dist.pointMass y))
      = ∑ y : α, (Fintype.card α : Rat)⁻¹ *
          Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) :=
    Finset.sum_congr rfl (fun y _ => by rw [GSR.mass_uniformDist])
  have h3 : ∑ y : α, (Fintype.card α : Rat)⁻¹ *
        Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
          (FiniteKernel.run K t (Dist.pointMass y))
      = (Fintype.card α : Rat)⁻¹ *
          ∑ y : α, Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) :=
  by rw [← Finset.mul_sum]
  exact le_trans h1 (le_of_eq (h2.trans h3))

namespace FiniteDeck

/-- **The averaging step for the fair a-shuffle (D1/D2 coupling track).**
Instantiation of `tv_run_pointMass_le_avg_uniform` at
`K = aShuffleKernel N a` (stationary by `aShuffleKernel_preserves_uniform`),
with `Fintype.card (Deck N) = N!`: the distance from the `t`-step a-shuffle
law started at a single deck to the uniform law is at most `(N!)⁻¹` times the
sum of the pairwise distances of the `t`-step laws over all `N!` starting
decks.  Chained with `exists_swap_chain` (`≤ N - 1` transposition steps) and
a one-transposition coupling bound `s`, this gives
`TV(δ_d H_seq, U) ≤ min (1, (N - 1) * s)`. -/
theorem aShuffleKernel_tv_run_pointMass_le_avg (N a : Nat) (hn : 0 < N) (ha : N ≤ a)
    (x : Deck N) (t : Nat) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass x))
        (GSR.uniformDist (Deck N))
      ≤ (Nat.factorial N : Rat)⁻¹ *
          ∑ y : Deck N,
            Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass x))
              (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass y)) := by
  have hcard : Fintype.card (Deck N) = Nat.factorial N := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have h := tv_run_pointMass_le_avg_uniform (aShuffleKernel N a hn ha) x t
    aShuffleKernel_preserves_uniform
  rw [hcard] at h
  exact h

end FiniteDeck

end Shufflemath