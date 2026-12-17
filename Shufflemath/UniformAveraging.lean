module

public import Mathlib.Tactic

public import Mathlib.Data.Fintype.Perm

public import Shufflemath.TotalVariation

public import Shufflemath.GSR

public import Shufflemath.FiniteDeck.UniformComponent

public import Shufflemath.FiniteDeck.TranspositionDistance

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
established for decks one transposition apart -- the assembly is
`FiniteDeck.aShuffleKernel_tv_run_pointMass_le_min` below, which takes the
adjacent-pair bound `s` as a hypothesis and produces the `min` form.  For
kernels whose coupling bounds **all** pairs, `tv_run_pointMass_le_of_pair_le`
gives `TV(δ_d H_seq, U) ≤ s` directly -- no chain factor.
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

/-- **All-pairs assembly: no chain factor.**  If the `t`-step laws of *every*
pair of starting points are within `s` in total variation, then the `t`-step
law from a single start is within `s` of the stationary reference law: the
pairwise bounds average again to `s`.  This is the assembly to use whenever a
coupling bounds **all** pairs -- e.g. the uniform-component pair contraction
`FiniteDeck.aShuffleKernel_tv_pair_run_le_pow` (`s = (1 - α)^t`, giving
`TV(ρ_x, U) <= (1 - α)^t` with no `(N-1)`), or a verified finite-kernel
pair-survival DP.  The transposition-chain assembly
`aShuffleKernel_tv_run_pointMass_le_min` pays the `(N - 1)` chain factor
only because a one-transposition coupling bounds *adjacent* pairs alone. -/
theorem tv_run_pointMass_le_of_pair_le {α : Type*} [Fintype α] [DecidableEq α]
    (K : FiniteKernel α α) (ν : Dist α) (x : α) (t : Nat) (s : Rat)
    (hstat : FiniteKernel.apply ν K = ν)
    (hpair : ∀ y : α, Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
        (FiniteKernel.run K t (Dist.pointMass y)) ≤ s) :
    Dist.tv (FiniteKernel.run K t (Dist.pointMass x)) ν ≤ s := by
  have h := tv_run_pointMass_le_sum_avg K ν x t hstat
  calc Dist.tv (FiniteKernel.run K t (Dist.pointMass x)) ν
      ≤ ∑ y : α, Dist.mass ν y *
          Dist.tv (FiniteKernel.run K t (Dist.pointMass x))
            (FiniteKernel.run K t (Dist.pointMass y)) := h
    _ ≤ ∑ y : α, Dist.mass ν y * s :=
        Finset.sum_le_sum (fun y _ =>
          mul_le_mul_of_nonneg_left (hpair y) (Dist.mass_nonneg ν y))
    _ = s := by
        rw [← Finset.sum_mul, Dist.sum_mass, one_mul]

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

/-- **Final D1 assembly: `min (1, (N-1) * s)`.**  If the `t`-step laws of any
two decks differing by one transposition are within `s` in total variation,
then the `t`-step a-shuffle law from any single deck is within `min (1,
(N-1) * s)` of the uniform law.  The proof is the scaffold's D1 chain:
averaging against the stationary uniform (`aShuffleKernel_tv_run_pointMass_le_avg`),
a transposition chain of length at most `N - 1` from `x` to each `y`
(`exists_swap_chain`), telescoping along the chain (`tv_le_sum_chain`), and
the trivial `TV <= 1` for the `min`.

For the fair a-shuffle, `FiniteDeck.aShuffleKernel_tv_pair_run_le_pow`
supplies such an `s` for **all** pairs (with `s = (1 - α)^t`, recovering
`TV(ρ_x, U) <= (1 - α)^t`); the value of this assembly is for kernels where
the coupling only bounds adjacent pairs -- e.g. finite GSR batch kernels via
the pair-survival DP, where `s` is the DP's survival maximum.  When an
all-pairs bound `s` is available instead, the chain factor is unnecessary:
`tv_run_pointMass_le_of_pair_le` above applies directly. -/
theorem aShuffleKernel_tv_run_pointMass_le_min {N a : Nat} (hn : 0 < N)
    (ha : N ≤ a) (x : Deck N) (t : Nat) (s : Rat) (hs : 0 ≤ s)
    (hpair : ∀ (w τ : Deck N), τ.IsSwap →
      Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass w))
        (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass (w * τ))) ≤ s) :
    Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass x))
        (GSR.uniformDist (Deck N))
      ≤ min 1 (((N - 1 : Nat) : Rat) * s) := by
  have hne : (Nat.factorial N : Rat) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  -- Chain bound: for every `y`, `TV(ρ_x, ρ_y) <= (N - 1) * s`.
  have hchain (y : Deck N) :
      Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass x))
          (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass y))
        ≤ ((N - 1 : Nat) : Rat) * s := by
    obtain ⟨k, z, hkle, hz0, hzend, hzstep⟩ := exists_swap_chain N x y
    have hstep (i : Fin k) :
        Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
            (Dist.pointMass (z i.castSucc)))
          (FiniteKernel.run (aShuffleKernel N a hn ha) t
            (Dist.pointMass (z i.succ))) ≤ s := by
      obtain ⟨τ, hτ, hzeq⟩ := hzstep i
      rw [hzeq]
      exact hpair _ τ hτ
    have htele :
        Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
            (Dist.pointMass (z 0)))
          (FiniteKernel.run (aShuffleKernel N a hn ha) t
            (Dist.pointMass (z (Fin.last k))))
      ≤ ∑ i : Fin k,
          Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
              (Dist.pointMass (z i.castSucc)))
            (FiniteKernel.run (aShuffleKernel N a hn ha) t
              (Dist.pointMass (z i.succ))) :=
      tv_le_sum_chain k (fun i => FiniteKernel.run (aShuffleKernel N a hn ha) t
        (Dist.pointMass (z i)))
    rw [hz0, hzend] at htele
    calc Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
          (Dist.pointMass x))
          (FiniteKernel.run (aShuffleKernel N a hn ha) t (Dist.pointMass y))
        ≤ ∑ i : Fin k,
            Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
                (Dist.pointMass (z i.castSucc)))
              (FiniteKernel.run (aShuffleKernel N a hn ha) t
                (Dist.pointMass (z i.succ))) := htele
      _ ≤ ∑ i : Fin k, s := Finset.sum_le_sum (fun i _ => hstep i)
      _ = (k : Rat) * s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((N - 1 : Nat) : Rat) * s :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkle) hs
  -- Average over all starts.
  have havg := aShuffleKernel_tv_run_pointMass_le_avg N a hn ha x t
  have hmain : Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
        (Dist.pointMass x)) (GSR.uniformDist (Deck N))
      ≤ ((N - 1 : Nat) : Rat) * s := by
    calc Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
          (Dist.pointMass x)) (GSR.uniformDist (Deck N))
        ≤ (Nat.factorial N : Rat)⁻¹
          * ∑ y : Deck N,
            Dist.tv (FiniteKernel.run (aShuffleKernel N a hn ha) t
                (Dist.pointMass x))
              (FiniteKernel.run (aShuffleKernel N a hn ha) t
                (Dist.pointMass y)) := havg
      _ ≤ (Nat.factorial N : Rat)⁻¹
          * ∑ y : Deck N, ((N - 1 : Nat) : Rat) * s := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun y _ => hchain y)) ?_
          exact inv_nonneg.mpr (Nat.cast_nonneg _)
      _ = ((N - 1 : Nat) : Rat) * s := by
          rw [Finset.sum_const, Finset.card_univ,
            show Fintype.card (Deck N) = Nat.factorial N from by
              rw [Fintype.card_perm, Fintype.card_fin],
            nsmul_eq_mul, inv_mul_cancel_left₀ hne]
  exact le_min (Dist.tv_le_one _ _) hmain

end FiniteDeck

end Shufflemath