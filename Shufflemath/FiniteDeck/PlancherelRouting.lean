/-
Copyright (c) 2026 Jon Crall.
All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Shufflemath.FiniteDeck.PositionAction
public import Shufflemath.FiniteDeck.PlancherelSymmetry
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

/-!
# Routing-certificate instantiation: deck relabelling commutes with the position action

The Plancherel routing certificate needs `chi2 (P^R x, U)` to be
start-independent, where `P` is the routing round and `U` the uniform
full-deck law.  `PlancherelSymmetry` supplies the algebra: a kernel that
commutes, in mass form, with a transitive group action has constant row
sums of squares, hence constant chi-square against the uniform law.  This
module discharges the two hypotheses for the actual physical round.

The state space is the deck type `Deck N = Equiv.Perm (Fin N)` (position →
card identity), and the routing round is an instance of
`permutationActionKernel` (PositionAction): a state-independent law of
position permutations pushes each deck `d` forward by `p ↦ p.trans d`.
The acting group is deck relabelling, `g • d = g * d = g ∘ d` — the regular
left action of the permutation group on itself (`Monoid.toMulAction`), i.e.
relabeling the cards by `g`.

1. `deck_perm_transitive` — relabelling acts transitively on decks:
   `g = d₂ * d₁⁻¹` carries `d₁` to `d₂`.
2. `mass_map_deck_relabel` — pushing a distribution forward by the bijection
   `q ↦ g * q` moves mass at `z` to mass at `g⁻¹ * z` (fiber singleton).
3. `permutationActionKernel_commutes` — the mass-form commutation
   `mass (K (g • d)) z = mass (K d) (g⁻¹ • z)` for `K = permutationActionKernel noise`:
   `K (g * d) = (K d).map (q ↦ g * q)` by reassociation of composition
   (`trans p (g * d) = g * (d * p)` and `StdSimplex.map_comp`), then step 2.
4. `rowSq_permutationActionKernel_const` / `chi2_permutationActionKernel_const` —
   the start-independence conclusions, by instantiating
   `rowSq_const_of_equivariant` / `chi2_kernel_row_const_of_transitive`.

This is Lean increment 2, layer 2b, per
`docs/planning/proof-strategies/2026-12-22-plancherel-trace-lean-status.md`.
The representation-theoretic pieces (W_k conditional expectation, C(N,k)
multiplicity, hook-length tail) come in later increments.
-/

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

variable {N : Nat}

/-- **Deck relabelling acts transitively on decks.**  The relabelling action
is the regular left action `g • d = g * d = g ∘ d` of `Equiv.Perm (Fin N)`
on itself (`Monoid.toMulAction`); the permutation carrying `d₁` to `d₂` is
`d₂ * d₁⁻¹`.  This is the `htrans` hypothesis of
`chi2_kernel_row_const_of_transitive`. -/
theorem deck_perm_transitive (d₁ d₂ : Deck N) :
    ∃ g : Equiv.Perm (Fin N), g • d₁ = d₂ := by
  refine ⟨d₂ * d₁⁻¹, ?_⟩
  show (d₂ * d₁⁻¹) * d₁ = d₂
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- **Mass of a pushforward under deck relabelling.**  Pushing `μ` forward by
the bijection `q ↦ g * q` moves the mass at `z` to the mass at `g⁻¹ * z`:
the fiber of `z` under `q ↦ g * q` is the singleton `{g⁻¹ * z}`
(`g * x = z ↔ x = g⁻¹ * z` in the group `Deck N`). -/
theorem mass_map_deck_relabel (g : Deck N) (μ : Dist (Deck N)) (z : Deck N) :
    Dist.mass (μ.map (fun q => g * q)) z = Dist.mass μ (g⁻¹ * z) := by
  have : DecidableEq (Deck N) := Classical.decEq _
  rw [Dist.map_mass_eq_univ_fiber]
  have hiff (x : Deck N) : (g * x = z ↔ x = g⁻¹ * z) := by
    constructor
    · intro h
      have h1 : g⁻¹ * (g * x) = x := by
        rw [← mul_assoc, inv_mul_cancel, one_mul]
      rw [← h1, h]
    · intro h
      rw [h, ← mul_assoc, mul_inv_cancel, one_mul]
  simp only [hiff]
  rw [Finset.sum_eq_single_of_mem (g⁻¹ * z) (Finset.mem_univ _)
    (fun b _ hb => ite_eq_right hb)]
  exact ite_eq_left rfl

/-- **The position-action kernel commutes with deck relabelling (mass form).**
For `K = permutationActionKernel noise`,

    mass (K (g • d)) z = mass (K d) (g⁻¹ • z).

Proof: `g • d = g * d = g ∘ d`, and `trans p (g * d) = g * (d * p)`, so
`K (g * d) = (K d).map (fun q => g * q)` by reassociation of composition
(`StdSimplex.map_comp`); then `mass_map_deck_relabel` moves the fiber.
This is the `hcomm` hypothesis of `chi2_kernel_row_const_of_transitive`. -/
theorem permutationActionKernel_commutes (noise : Dist (Deck N))
    (g d z : Deck N) :
    Dist.mass (permutationActionKernel noise (g • d)) z =
    Dist.mass (permutationActionKernel noise d) (g⁻¹ • z) := by
  show Dist.mass (permutationActionKernel noise (g * d)) z =
    Dist.mass (permutationActionKernel noise d) (g⁻¹ * z)
  have hK : permutationActionKernel noise (g * d) =
      (permutationActionKernel noise d).map (fun q => g * q) := by
    have hcomp : (fun p => Equiv.trans p (g * d)) =
        (fun q => g * q) ∘ (fun p => d * p) := by
      funext p
      apply Equiv.ext
      intro x
      simp [Equiv.trans_apply, Equiv.Perm.mul_apply]
    have hback : (fun p => Equiv.trans p d) = (fun p => d * p) := by
      funext p
      exact (Equiv.Perm.mul_def d p).symm
    calc permutationActionKernel noise (g * d)
        = noise.map ((fun q => g * q) ∘ (fun p => d * p)) := by
          rw [permutationActionKernel_eq_map, hcomp]
      _ = (noise.map (fun p => d * p)).map (fun q => g * q) :=
          Convexity.StdSimplex.map_comp noise (fun p => d * p) (fun q => g * q)
      _ = (permutationActionKernel noise d).map (fun q => g * q) := by
          rw [permutationActionKernel_eq_map, ← hback]
  rw [hK, mass_map_deck_relabel]

/-- **Constant row sums of squares for any position-action kernel.**
Instantiating `rowSq_const_of_equivariant` with the deck-relabelling action:
`sum_z mass (K x) z ^ 2` is the same for every start deck `x`, where
`K = permutationActionKernel noise`.  Equivalently, the Hilbert-Schmidt
norm of `K` is start-independent. -/
theorem rowSq_permutationActionKernel_const (noise : Dist (Deck N)) (x y : Deck N) :
    ∑ z, (Dist.mass (permutationActionKernel noise x) z) ^ 2 =
    ∑ z, (Dist.mass (permutationActionKernel noise y) z) ^ 2 :=
  rowSq_const_of_equivariant (permutationActionKernel noise)
    (permutationActionKernel_commutes noise) deck_perm_transitive x y

/-- **Start-independence of chi-square for any position-action kernel.**
The certificate's key structural step, instantiated: for the routing round
`P = permutationActionKernel noise` (a state-independent law of position
permutations, which the ideal riffle/deal rounds are),

    chi2 (P x, U) = chi2 (P y, U)   for every start decks x, y,

so `chi2 (P^R x, U)` may be replaced by the single Hilbert-Schmidt quantity
`||P^R||_HS^2 - 1` (`chi2_kernel_row_eq_hs_sum` plus the constant row-sums). -/
theorem chi2_permutationActionKernel_const (noise : Dist (Deck N)) (x y : Deck N) :
    chi2 (permutationActionKernel noise x) (GSR.uniformDist (Deck N)) =
    chi2 (permutationActionKernel noise y) (GSR.uniformDist (Deck N)) := by
  have : DecidableEq (Deck N) := Classical.decEq _
  exact chi2_kernel_row_const_of_transitive
    (permutationActionKernel noise)
    (permutationActionKernel_commutes noise) deck_perm_transitive x y

end FiniteDeck
end Shufflemath