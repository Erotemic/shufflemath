module

public import Shufflemath.TotalVariation

-- The protocol theorems whnf `dobrushinCoeff (compList …)` (a max over all row pairs of the
-- composed kernel) while elaborating the telescoping bounds.  That one-time definitional
-- expansion peaks at ~1.5k heartbeats (measured: this file builds at `maxHeartbeats` 2000 but
-- not 1000), comfortably inside Lean's default cap of 100000, so no local bump is needed —
-- the earlier 400000 hedge was ~200x over-provisioned and is removed here.

-- Only what the results use; the full file is `Earlier/Perturbation.lean`.

@[expose] public section

namespace Shufflemath


/-!
## Perturbation bounds for kernel protocols

How much does one step of a protocol matter? If two kernels `K` and `L`
differ, then pushing the **same** distribution through each of them is
apart in total variation by at most the kernels' `kernelDiscrepancy`
(`apply_discrepancy_bound`) — the same weighted-Fubini argument as
`Dist.kernel_contraction` with one side fixed. `compList` composes a list
of kernels in execution order.

Protocol-scale bounds, strongest to crudest (composition convention
throughout: `compList [K_0, …, K_n]` runs `K_0` first, then `K_1`, …, so
`Ks.zip Ls` pairs step `i` with step `i`):

- `weightedTelescope` (flagship, product-weighted, no contraction
  hypothesis): same-length protocols from the same start are at most
  `∑_i Δ(K_i, L_i) · ∏_{j>i} δ(L_j)` — each one-step discrepancy damped by
  the product of the Dobrushin coefficients of the common L-side tail
  strictly after it (`weightedTelescopeBound`). No hypothesis beyond equal
  lengths: the K side only ever enters through the one-step
  discrepancies, and every kernel's coefficient is ≤ 1 automatically.
  The product weight is an upper bound on the exact contraction of the
  composed tail `δ(L_{i+1} ⋯ L_{n-1})`, which can be strictly smaller —
  this is a product-weighted bound, not an absolutely sharp one.
- `hybridTelescope_uniform`: corollary damping the tail products by a
  common `d` to the tail length — the telescoping sum `telescopeBound d Δ`
  — under the single hypothesis that every L kernel *after the first
  step* (the suffix `Ls.drop 1`) has Dobrushin coefficient ≤ `d`; the
  first kernel `L_0` never appears in a tail product and is
  unconstrained.
- `crudeTelescope` (crudest): the `d := 1` case — the plain sum of the
  per-step discrepancies, with no hypothesis at all.
- `weightedTelescope_2step` / `weightedTelescope_3step`: pinned indexing
  regression examples (`Δ_0·δ(L_1) + Δ_1` and
  `Δ_0·δ(L_1)·δ(L_2) + Δ_1·δ(L_2) + Δ_2`).

Why the product weight is valid — the D-side payoff:
`Dobrushin.dobrushinCoeff` and `Dobrushin.dobrushinCoeff_submult` on the
one side, and here `compList_submult` — the coefficient of a composed
list is at most the product of the coefficients, so the product of
per-step coefficients bounds the whole-tail contraction.

The telescoping sum `telescopeBound d Δ = Δ₀·dⁿ⁻¹ + … + Δₙ₋₁` damps each
position by the number of steps remaining after it: the first step is
damped the most, the last not at all. A one-step protocol (`[K]` vs `[L]`)
reduces to `apply_discrepancy_bound` (`hybridTelescope_n1`).
-/

variable {alpha beta : Type*}

/-- Compose a list of kernels in execution order: `compList [K1, K2]` runs
`K1` first, then `K2` (matching the `comp` convention). -/
noncomputable def compList (Ks : List (FiniteKernel alpha alpha)) : FiniteKernel alpha alpha :=
  List.foldr FiniteKernel.comp FiniteKernel.identity Ks

@[simp]
theorem compList_nil : compList [] = (FiniteKernel.identity : FiniteKernel alpha alpha) := by simp [compList]

@[simp]
theorem compList_cons (K : FiniteKernel alpha alpha) (Ks : List (FiniteKernel alpha alpha)) :
    compList (K :: Ks) = FiniteKernel.comp K (compList Ks) := by simp [compList]

end Shufflemath
end
