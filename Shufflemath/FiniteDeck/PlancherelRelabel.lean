module
public import Shufflemath.FiniteDeck.MultiExchange
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sets
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Tactic

/-!
# Card-relabeling on the allocation space: the action and its transitivity

The routing certificate's state space is the allocation space
`Allocation N p n` (owner functions `Fin N → Fin p` with per-pile counts `n`).
The routing operator `P` commutes with relabelling of cards, and relabelling
acts transitively on allocations, so `chi2_kernel_row_const_of_transitive`
(in `PlancherelSymmetry`) applies: `chi2 (P^R x, U)` is start-independent and
equals the Hilbert-Schmidt norm minus one.

This module supplies the ingredients for that instantiation:

1. `Allocation.relabelSMul` — the `Equiv.Perm (Fin N)` action
   `g • A = ⟨A.val ∘ g⁻¹, …⟩` (relabel the cards by `g`), with its `MulAction`
   instance.  Fiber counts are preserved because `g` is a bijection, so the
   result is again an allocation of profile `n`.
2. `Allocation.card_fiber` — the fiber of an allocation at pile `i` has
   cardinality `n i`.
3. `Allocation.exists_perm_comp` / `Allocation.perm_smul_transitive` — any two
   allocations with the same capacity profile lie in one orbit.  The fiber-wise
   bijections (from `Fintype.equivOfCardEq`, both fibers having cardinality
   `n i`) are glued into a single permutation with `Equiv.sigmaFiberEquiv` and
   `Equiv.sigmaCongrRight`, which avoids the dependent-index bookkeeping of a
   pointwise `Finset` glue.

This is Lean increment 2, layer 2, per
`docs/planning/proof-strategies/2026-12-22-plancherel-trace-lean-status.md`
and guide section 5.5.  The representation-theoretic pieces (W_k conditional
expectation, C(N,k) multiplicity, hook-length tail) come in later increments.
-/

@[expose] public section

namespace Shufflemath.FiniteDeck

variable {N p : Nat} {n : Fin p → Nat}

namespace Allocation

/-- **The relabeling action on allocations.**  Relabeling cards by `g` sends the
owner function `A.val` to `A.val ∘ g⁻¹`: the card `g x` inherits the pile of
card `x`.  Fiber counts are preserved because `g` is a bijection, so the result
is again an allocation of profile `n`. -/
noncomputable def relabelSMul (g : Equiv.Perm (Fin N))
    (A : Allocation N p n) : Allocation N p n :=
  ⟨fun x => A.val (g⁻¹ x), by
    intro i
    show (Finset.univ.filter (fun x => A.val (g⁻¹ x) = i)).card = n i
    have hbij : Function.Bijective (g : Fin N → Fin N) := g.bijective
    have hfilter :
        Finset.univ.filter (fun x => A.val (g⁻¹ x) = i) =
          (Finset.univ.filter (fun y => A.val y = i)).image g := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨g⁻¹ x, hx, by rw [Equiv.Perm.inv_def]; exact Equiv.apply_symm_apply g x⟩
      · rintro ⟨y, hy, hxy⟩
        have hgy : g⁻¹ x = y := by
          rw [← hxy, Equiv.Perm.inv_def]
          exact Equiv.symm_apply_apply g y
        rw [hgy]
        exact hy
    rw [hfilter, Finset.card_image_of_injective _ hbij.injective]
    exact A.property i⟩

/-- The relabeling action is a group action. -/
noncomputable instance instMulActionPerm :
    MulAction (Equiv.Perm (Fin N)) (Allocation N p n) where
  smul := relabelSMul
  one_smul A := by
    show relabelSMul 1 A = A
    apply Subtype.ext
    funext x
    show A.val ((1 : Equiv.Perm (Fin N))⁻¹ x) = A.val x
    have h : (1 : Equiv.Perm (Fin N))⁻¹ x = x := by
      rw [Equiv.Perm.inv_def, Equiv.Perm.one_def, Equiv.refl_symm, Equiv.refl_apply]
    exact congrArg A.val h
  mul_smul g h A := by
    show relabelSMul (g * h) A = relabelSMul g (relabelSMul h A)
    apply Subtype.ext
    funext x
    show A.val ((g * h)⁻¹ x) = A.val (h⁻¹ (g⁻¹ x))
    simp only [mul_inv_rev, Equiv.Perm.mul_apply]

/-- The fiber of an allocation at pile `i`: the cards assigned to pile `i`. -/
abbrev fiber (A : Allocation N p n) (i : Fin p) : Type := {x : Fin N // A.val x = i}

/-- The fiber cardinality is the capacity. -/
theorem card_fiber (A : Allocation N p n) (i : Fin p) :
    Fintype.card (fiber A i) = n i := by
  show Fintype.card {x : Fin N // A.val x = i} = n i
  rw [Fintype.card_of_subtype (Finset.univ.filter (fun x => A.val x = i)) (by simp)]
  exact A.property i

/-- **Transitivity by composition.**  Any two allocations with the same capacity
profile are related by a permutation: there is `g : Equiv.Perm (Fin N)` with
`B.val = A.val ∘ g`, i.e. `g` carries the `B`-fiber at each pile into the
`A`-fiber at that pile.

Proof: fiber-wise the two fibers both have cardinality `n i`, so
`Fintype.equivOfCardEq` gives `e i : fiber B i ≃ fiber A i`.  These are glued
into one permutation via the fiber decompositions `Fin N ≃ Σ i, fiber _ i`
(`Equiv.sigmaFiberEquiv`) and `Equiv.sigmaCongrRight`. -/
theorem exists_perm_comp (A B : Allocation N p n) :
    ∃ g : Equiv.Perm (Fin N), A.val ∘ g = B.val := by
  classical
  have hcard (i : Fin p) :
      Fintype.card (fiber B i) = Fintype.card (fiber A i) := by
    rw [card_fiber, card_fiber]
  let e : (i : Fin p) → fiber B i ≃ fiber A i :=
    fun i => Fintype.equivOfCardEq (hcard i)
  refine ⟨((Equiv.sigmaFiberEquiv B.val).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv A.val), ?_⟩
  funext x
  exact (e (B.val x) ⟨x, rfl⟩).property

/-- **Transitivity of the relabeling action.**  Any two allocations with the
same capacity profile lie in one orbit: there is `g` with `g • A = B`. -/
theorem perm_smul_transitive (A B : Allocation N p n) :
    ∃ g : Equiv.Perm (Fin N), g • A = B := by
  obtain ⟨g0, hg0⟩ := exists_perm_comp A B
  refine ⟨g0⁻¹, ?_⟩
  show relabelSMul g0⁻¹ A = B
  apply Subtype.ext
  funext x
  show A.val ((g0⁻¹)⁻¹ x) = B.val x
  rw [inv_inv]
  exact congrFun hg0 x

end Allocation

end Shufflemath.FiniteDeck