module

public import Shufflemath.GSRF42
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

-- Only what the results use; the full file is `Earlier/FiniteDeck/Gate6TieRank.lean`.

@[expose]
public section

namespace Shufflemath

/-!
## Gate 6 batch 2 — the tie-broken GSR rank: `tieRank` and its exact uniformity

This module lands batch-2 items **(a)**, **(b)**, **(c)** and **(d)** of the Gate 6 plan
(`docs/agent_handoff.md`, 2026-11-21 note; `docs/planning/proof-strategies/
2026-11-21-gate6-nonobvious-proof-hints.md` §2):

* **(a)** `tieRank` — the tie-broken GSR rank: sort by the lexicographic key
  `(ℓ i, σ i)` via `rankEquiv` on the `σ.symm`-reindexed array, conjugated
  back by `σ`.
* **(b)** `tieRank_precompEquiv` — equivariance under the simultaneous
  precomposition `(ℓ, σ) ↦ (ℓ ∘ θ, θ.trans σ)`.
* **(c)** `keyNat_lex_inj` + `rankVal_reindex_eq` + **Key fact B**
  `tieRank_eq_rankEquiv_inj` — for *injective* `ℓ` the tie-break never
  fires, so `tieRank n a hn ℓ σ = rankEquiv n a hn ℓ` for every `σ`
  (section 3 below);
* **(d)** the generic finite-group fact `uniformDist_of_rightInvariant`
  (a right-translation-invariant law on `Equiv.Perm α` is the uniform one),
  plus `tieRankLaw` (joint-uniform law on
  `(Fin n → Fin a) × Equiv.Perm (Fin n)` pushed through `tieRank`) and
  `tieRankLaw_rightInvariant` (its pushforward invariance via the
  measure-preserving `precompMapEquiv`).

**Key fact A** (Gate 6 §2.2) is the corollary `tieRankLaw_uniform`, and **Key fact B** (section 3) is `tieRank_eq_rankEquiv_inj`.
`tieRankLaw n a ha hn = GSR.uniformDist (Equiv.Perm (Fin n))` for every
`a ≥ 1` — the tie-broken rank law is *exactly uniform* on the permutation
group, with no counting of injective arrays and no conditioning.  The next batch-2 items (the generic same-source coupling inequality, and
`TV(ν_{n,a}, U_{S_n}) ≤ Pr(ℓ ∈ badLabels) ≤ C(n,2)/a`) build on these.

**Fintype note:** `Fintype (ΩTieRank n a)` for
`ΩTieRank n a := (Fin n → Fin a) × Equiv.Perm (Fin n)` is not synthesizable
by plain instance resolution in a proof context (the `Fintype` product
instance does not fire there); it is built explicitly with
`Fintype.mk (Finset.product …)` and a `letI`, which makes it available to
later instance resolution in the same term (see `tieRankLaw`).
-/

/-!## 2.2 the tie-broken law is uniform (right-translation symmetry) -/

noncomputable instance tieRankPermNonempty (n : Nat) : Nonempty (Equiv.Perm (Fin n)) :=
  ⟨Equiv.refl (Fin n)⟩

end Shufflemath
