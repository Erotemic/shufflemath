module
public import Shufflemath.FiniteDeck.PlancherelTrace
public import Shufflemath.GSR

/-!
# Plancherel Symmetry Layer

The start-independence step of the Plancherel routing certificate.  The
routing operator `P` commutes with relabelling of cards, and relabelling
acts transitively, so `chi2 (delta_x P, U)` is independent of the start
state `x` and equals the Hilbert-Schmidt norm of `P` minus one.  This
module proves the two algebraic facts that step needs:

1. `chi2_kernel_row` — the chi-square divergence of ANY kernel row against
   the uniform distribution is `N * sum_y K(x,y)^2 - 1` (exact rational
   arithmetic, no square roots).
2. `rowSq_const_of_equivariant` — a kernel commuting with a transitive
   group action has constant row sums of squares (reindex the sum by the
   group element carrying `x` to `y`).

Together with `Finset.sum_bij` reindexing, `chi2_kernel_row_eq_hs_sum`
gives `chi2 (K x, U) = sum_{a,b} K(a,b)^2 - 1` for every `x` — the
identity the Python certificate (`experiments/human_shuffle/plancherel.py`)
uses to reduce start-dependent chi-square to a single Hilbert-Schmidt
norm.  `chi2_kernel_row_const_of_transitive` is the start-independence
statement itself.

This is Lean increment 2, first layer, per
`docs/planning/proof-strategies/2026-12-22-plancherel-trace-lean-status.md`
and guide section 5.5.  The representation-theoretic pieces (W_k
conditional expectation, C(N,k) multiplicity, hook-length tail) come in
later increments; this layer is finite sums only.
-/

@[expose] public section

namespace Shufflemath

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/-- **Chi-square of a kernel row against the uniform distribution.**

For any finite stochastic kernel `K` on `α` and any start `x`,

    chi2 (K x) U = N * sum_y (K x y)^2 - 1,

with `N = card α`, in exact rationals.  This is the row-wise form of the
chi-square/Hilbert-Schmidt identity; the `-1` comes from the row summing
to one (`Dist.sum_mass`) and the uniform column summing to one. -/
theorem chi2_kernel_row (K : FiniteKernel α α) (x : α) :
    chi2 (K x) (GSR.uniformDist α) =
      (Fintype.card α : Rat) * ∑ y, (Dist.mass (K x) y) ^ 2 - 1 := by
  have hN : (Fintype.card α : Rat) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hU (y : α) : Dist.mass (GSR.uniformDist α) y = (Fintype.card α : Rat)⁻¹ :=
    GSR.mass_uniformDist y
  have hterm (y : α) :
      (Dist.mass (K x) y - Dist.mass (GSR.uniformDist α) y) ^ 2 /
          Dist.mass (GSR.uniformDist α) y =
      (Fintype.card α : Rat) * (Dist.mass (K x) y) ^ 2
        - 2 * Dist.mass (K x) y + (Fintype.card α : Rat)⁻¹ := by
    rw [hU y]
    field_simp
    ring
  calc chi2 (K x) (GSR.uniformDist α)
      = ∑ y : α, (Dist.mass (K x) y - Dist.mass (GSR.uniformDist α) y) ^ 2 /
          Dist.mass (GSR.uniformDist α) y := by
        simp only [chi2]
    _ = ∑ y : α, ((Fintype.card α : Rat) * (Dist.mass (K x) y) ^ 2
          - 2 * Dist.mass (K x) y + (Fintype.card α : Rat)⁻¹) := by
        apply Finset.sum_congr rfl
        intro y _
        exact hterm y
    _ = (Fintype.card α : Rat) * ∑ y, (Dist.mass (K x) y) ^ 2 - 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, Dist.sum_mass]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        field_simp
        ring

omit [DecidableEq α] [Nonempty α] in
/-- **Constant row sums of squares from equivariance.**

If a kernel `K` commutes with the action of a transitive group `G` —
in mass form, `mass (K (g • x)) z = mass (K x) (g⁻¹ • z)` for all `g`,
`x`, `z` — then the row sums of squares `sum_z mass (K x) z ^ 2` are the
same for every start `x`.  Proof: carry `x` to `y` by some `g`, apply the
commutation, and reindex the sum by the bijection `z ↦ g⁻¹ • z`.

(The kernel-level hypothesis `K (g • x) = (K x).map (MulAction.toPerm g)`
implies the mass form via the pushforward mass formula; the mass form is
stated because it is what the reindexing needs.) -/
theorem rowSq_const_of_equivariant {G : Type*} [Group G] [MulAction G α]
    (K : FiniteKernel α α)
    (hcomm : ∀ (g : G) (x : α) (z : α),
      Dist.mass (K (g • x)) z = Dist.mass (K x) (g⁻¹ • z))
    (htrans : ∀ x y : α, ∃ g : G, g • x = y)
    (x y : α) :
    ∑ z, (Dist.mass (K x) z) ^ 2 = ∑ z, (Dist.mass (K y) z) ^ 2 := by
  obtain ⟨g, hg⟩ := htrans x y   -- g • x = y
  have hmain : ∑ z, (Dist.mass (K y) z) ^ 2 = ∑ w, (Dist.mass (K x) w) ^ 2 := by
    calc ∑ z, (Dist.mass (K y) z) ^ 2
        = ∑ z, (Dist.mass (K (g • x)) z) ^ 2 := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← hg]
      _ = ∑ z, (Dist.mass (K x) (g⁻¹ • z)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro z _
          rw [hcomm]
      _ = ∑ w, (Dist.mass (K x) w) ^ 2 := by
          apply Finset.sum_bij (fun (z : α) _ => g⁻¹ • z)
          · intro z _
            exact Finset.mem_univ _
          · intro z₁ _ z₂ _ h
            have h1 : g • g⁻¹ • z₁ = z₁ := by
              rw [← mul_smul, mul_inv_cancel, one_smul]
            have h2 : g • g⁻¹ • z₂ = z₂ := by
              rw [← mul_smul, mul_inv_cancel, one_smul]
            rw [← h1, ← h2, h]
          · intro w _
            exact ⟨g • w, Finset.mem_univ _, by
              rw [← mul_smul, inv_mul_cancel, one_smul]⟩
          · intro z _
            rfl
  exact hmain.symm

/-- **Chi-square as a Hilbert-Schmidt norm minus one.**

When the row sums of squares are constant (e.g. by
`rowSq_const_of_equivariant`), the chi-square divergence of every kernel
row against the uniform distribution equals the full Hilbert-Schmidt sum
minus one:

    chi2 (K x) U = sum_{a,b} K(a,b)^2 - 1    for every x.

This is start-independent — the identity the Plancherel certificate uses
to replace the start-dependent `chi2 (delta_x P^R, U)` by `||P^R||_HS^2 - 1`. -/
theorem chi2_kernel_row_eq_hs_sum (K : FiniteKernel α α)
    (hrow : ∀ x y : α, ∑ z, (Dist.mass (K x) z) ^ 2 = ∑ z, (Dist.mass (K y) z) ^ 2)
    (x : α) :
    chi2 (K x) (GSR.uniformDist α) =
      ∑ a : α, ∑ b : α, (Dist.mass (K a) b) ^ 2 - 1 := by
  rw [chi2_kernel_row]
  have h1 : ∑ a : α, ∑ b : α, (Dist.mass (K a) b) ^ 2 =
      (Fintype.card α : Rat) * ∑ b, (Dist.mass (K x) b) ^ 2 := by
    rw [Finset.sum_congr rfl (fun a _ => hrow a x)]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [h1]

/-- **Start-independence of chi-square under transitive symmetry.**

The certificate's key structural step: if the kernel commutes with a
transitive group action (deck relabelling), then `chi2 (K x, U)` is the
same for every start state `x`. -/
theorem chi2_kernel_row_const_of_transitive {G : Type*} [Group G] [MulAction G α]
    (K : FiniteKernel α α)
    (hcomm : ∀ (g : G) (x : α) (z : α),
      Dist.mass (K (g • x)) z = Dist.mass (K x) (g⁻¹ • z))
    (htrans : ∀ x y : α, ∃ g : G, g • x = y)
    (x y : α) :
    chi2 (K x) (GSR.uniformDist α) = chi2 (K y) (GSR.uniformDist α) := by
  rw [chi2_kernel_row, chi2_kernel_row,
    rowSq_const_of_equivariant K hcomm htrans x y]

end Shufflemath