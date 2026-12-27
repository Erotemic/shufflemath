module

public import Mathlib.Tactic

public import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.Algebra.Group.End

public import Mathlib.Data.Fin.Tuple.Basic

public import Mathlib.GroupTheory.Perm.Support.Finset.Basic

public import Earlier.TotalVariation

/-!
# Transposition distance and chain telescoping (§D2 coupling track)

This module supplies the purely combinatorial infrastructure for the §D2
pair-coupling certificate:

* `swap_decomposition_aux` / `exists_swap_decomposition`: every permutation of
  `Fin N` is a product of at most `N - 1` transpositions (`Equiv.Perm.IsSwap`),
  proved by induction on a bound for the support cardinality (a moved point
  and its image are both in the support, so the support shrinks by at least
  one element per peeled swap).
* `exists_swap_chain_of_list` / `exists_swap_chain`: any two permutations
  `x`, `y` are joined by a chain `x = z 0, z 1, …, z k = y` with `k ≤ N - 1`
  in which every step right-multiplies by a single transposition.
* `tv_le_sum_chain`: telescoping of total variation distance along a chain,
  `tv (z 0) (z (last k)) ≤ ∑ i, tv (z i.castSucc) (z i.succ)` — the triangle-
  inequality half of the coupling bound.

No dynamics appear here: the coupling inequality for one transposition and
the pair-survival estimate are separate increments.
-/

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-- Auxiliary induction for `exists_swap_decomposition`: a permutation whose
support has at most `m` elements is a product of at most `m - 1` transpositions.
The truncated subtraction makes the `m = 0` base case (`σ = 1`, empty list)
well formed; the step uses that `σ ≠ 1` forces `2 ≤ σ.supportFinset.card`, since a
moved point `i` has `σ i ≠ i` in the support as well. -/
theorem swap_decomposition_aux (N : Nat) :
    ∀ (m : Nat) (σ : Equiv.Perm (Fin N)), σ.supportFinset.card ≤ m →
      ∃ l : List (Equiv.Perm (Fin N)),
        (∀ τ ∈ l, τ.IsSwap) ∧ σ = l.prod ∧ l.length ≤ m - 1 := by
  intro m
  induction m with
  | zero =>
    intro σ hσ
    have hempty : σ.supportFinset = ∅ :=
      Finset.card_eq_zero.mp (Nat.le_zero.mp hσ)
    have h1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hempty
    refine ⟨[], ?_, ?_, Nat.zero_le _⟩
    · intro τ hτ
      simp at hτ
    · rw [List.prod_nil]
      exact h1
  | succ k ih =>
    intro σ hσ
    by_cases hσ1 : σ = 1
    · refine ⟨[], ?_, ?_, Nat.zero_le _⟩
      · intro τ hτ
        simp at hτ
      · rw [List.prod_nil]
        exact hσ1
    · -- σ ≠ 1: pick a moved point and bound the support from below by 2.
      have hne : σ.supportFinset.Nonempty :=
        Finset.ne_empty_iff_nonempty.mp
          fun h => hσ1 (Equiv.Perm.support_eq_empty_iff.mp h)
      obtain ⟨i, hi⟩ := hne
      have hij0 : σ i ≠ i := Equiv.Perm.mem_support.mp hi
      have hge2 : 2 ≤ σ.supportFinset.card := by
        have hj : σ i ∈ σ.supportFinset := by
          rw [Equiv.Perm.mem_support]
          intro hcon
          exact hij0 (σ.injective hcon.symm).symm
        have hsub : ({i, σ i} : Finset (Fin N)) ⊆ σ.supportFinset := by
          intro x hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hi
          · exact hj
        calc (2 : Nat) = ({i, σ i} : Finset (Fin N)).card :=
              (Finset.card_pair hij0.symm).symm
          _ ≤ σ.supportFinset.card := Finset.card_le_card hsub
      have hk1 : 1 ≤ k := by omega
      -- Peel one transposition: left-multiplying by `swap i (σ i)` fixes `i`.
      have hτ : (Equiv.swap i (σ i)).IsSwap := ⟨i, σ i, hij0.symm, rfl⟩
      have hfixed : (Equiv.swap i (σ i) * σ) i = i := by
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
      have hsub : (Equiv.swap i (σ i) * σ).supportFinset ⊆ σ.supportFinset.erase i := by
        intro x hx
        have hxi : x ≠ i := by
          intro hcon
          subst hcon
          rw [Equiv.Perm.mem_support] at hx
          exact hx hfixed
        have hfix : σ x ≠ x := by
          intro hfix
          have h1 : (Equiv.swap i (σ i) * σ) x = Equiv.swap i (σ i) x := by
            rw [Equiv.Perm.mul_apply, hfix]
          rw [Equiv.Perm.mem_support] at hx
          rw [h1] at hx
          rw [Equiv.swap_apply_ne_self_iff] at hx
          obtain ⟨_, hxab⟩ := hx
          rcases hxab with h | h
          · exact hxi h
          · subst h
            exact hij0 (σ.injective hfix.symm).symm
        exact Finset.mem_erase.mpr ⟨hxi, Equiv.Perm.mem_support.mpr hfix⟩
      have hcard : (Equiv.swap i (σ i) * σ).supportFinset.card ≤ k := by
        calc (Equiv.swap i (σ i) * σ).supportFinset.card
            ≤ (σ.supportFinset.erase i).card := Finset.card_le_card hsub
          _ = σ.supportFinset.card - 1 := Finset.card_erase_of_mem hi
          _ ≤ k := by omega
      obtain ⟨l', hall', hprod', hlen'⟩ := ih (Equiv.swap i (σ i) * σ) hcard
      have hinv : Equiv.swap i (σ i) * Equiv.swap i (σ i) = 1 :=
        Equiv.swap_swap i (σ i)
      refine ⟨Equiv.swap i (σ i) :: l', ?_, ?_, ?_⟩
      · intro τ hmem
        rw [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact hτ
        · exact hall' τ hmem
      · rw [List.prod_cons, ← hprod']
        calc σ = 1 * σ := (one_mul σ).symm
          _ = (Equiv.swap i (σ i) * Equiv.swap i (σ i)) * σ := by rw [hinv]
          _ = Equiv.swap i (σ i) * (Equiv.swap i (σ i) * σ) :=
            mul_assoc _ _ _
      · rw [List.length_cons]
        omega

/-- Every permutation of `Fin N` is a product of at most `N - 1`
transpositions. -/
theorem exists_swap_decomposition (N : Nat) (σ : Equiv.Perm (Fin N)) :
    ∃ l : List (Equiv.Perm (Fin N)),
      (∀ τ ∈ l, τ.IsSwap) ∧ σ = l.prod ∧ l.length ≤ N - 1 := by
  obtain ⟨l, hall, hprod, hlen⟩ :=
    swap_decomposition_aux N σ.supportFinset.card σ (Nat.le_refl _)
  refine ⟨l, hall, hprod, ?_⟩
  have hle : σ.supportFinset.card ≤ N := by
    simpa using Finset.card_le_univ σ.supportFinset
  omega

/-- A list of transpositions induces a chain of permutations
`x = z 0, z 1, …, z l.length = x * l.prod` in which every step
right-multiplies by one transposition. -/
theorem exists_swap_chain_of_list (N : Nat) :
    ∀ (l : List (Equiv.Perm (Fin N))), (∀ τ ∈ l, τ.IsSwap) →
      ∀ (x : Equiv.Perm (Fin N)),
        ∃ z : Fin (l.length + 1) → Equiv.Perm (Fin N),
          z 0 = x ∧ z (Fin.last l.length) = x * l.prod ∧
            ∀ i : Fin l.length,
              ∃ τ : Equiv.Perm (Fin N),
                τ.IsSwap ∧ z i.succ = z i.castSucc * τ := by
  intro l
  induction l with
  | nil =>
    intro _ x
    refine ⟨fun _ => x, rfl, ?_, fun i => Fin.elim0 i⟩
    simp
  | cons τ l' ihl =>
    intro hall x
    have hτ : τ.IsSwap := hall τ (by simp)
    have hall' : ∀ τ' ∈ l', τ'.IsSwap :=
      fun τ' hmem => hall τ' (by simp [hmem])
    obtain ⟨w, hw0, hwend, hwstep⟩ := ihl hall' (x * τ)
    refine ⟨Fin.cons x w, by simp, ?_, ?_⟩
    · -- Endpoint: `z (last (l'.length + 1)) = x * (τ :: l').prod`.
      have hlast : Fin.last (τ :: l').length = (Fin.last l'.length).succ :=
        (Fin.succ_last _).symm
      rw [hlast, Fin.cons_succ, hwend, List.prod_cons, mul_assoc]
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · refine ⟨τ, hτ, ?_⟩
        rw [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero]
        exact hw0
      · obtain ⟨τ', hτ', hstep⟩ := hwstep j
        refine ⟨τ', hτ', ?_⟩
        rw [Fin.cons_succ]
        have hcast :
            (Fin.cons x w : Fin (l'.length + 2) → Equiv.Perm (Fin N))
              ((j.succ : Fin (l'.length + 1)).castSucc)
            = w (j.castSucc : Fin (l'.length + 1)) := by
          rw [show ((j.succ : Fin (l'.length + 1)).castSucc)
              = ((j.castSucc : Fin (l'.length + 1)).succ) from rfl,
            Fin.cons_succ]
        rw [hcast]
        exact hstep

/-- Any two permutations of `Fin N` are joined by a chain of at most `N - 1`
single-transposition steps: `z 0 = x`, `z (last k) = y`, and each step
`z (i+1) = z i * τ` right-multiplies by a transposition `τ`. -/
theorem exists_swap_chain (N : Nat) (x y : Equiv.Perm (Fin N)) :
    ∃ (k : Nat) (z : Fin (k + 1) → Equiv.Perm (Fin N)),
      k ≤ N - 1 ∧ z 0 = x ∧ z (Fin.last k) = y ∧
        ∀ i : Fin k,
          ∃ τ : Equiv.Perm (Fin N),
            τ.IsSwap ∧ z i.succ = z i.castSucc * τ := by
  obtain ⟨l, hl, hprod, hlen⟩ := exists_swap_decomposition N (x⁻¹ * y)
  obtain ⟨z, hz0, hzend, hzstep⟩ := exists_swap_chain_of_list N l hl x
  refine ⟨l.length, z, hlen, hz0, ?_, hzstep⟩
  rw [hzend, ← hprod, ← mul_assoc, mul_inv_cancel, one_mul]

/-- Chain telescoping for total variation distance: the distance between the
endpoints of a chain is at most the sum of the distances between consecutive
links (triangle inequality along `Fin.sum_univ_castSucc`). -/
theorem tv_le_sum_chain {α : Type*} [Fintype α] :
    ∀ (k : Nat) (z : Fin (k + 1) → Dist α),
      Dist.tv (z 0) (z (Fin.last k)) ≤
        ∑ i : Fin k, Dist.tv (z i.castSucc) (z i.succ) := by
  intro k
  induction k with
  | zero =>
    intro z
    rw [Fin.sum_univ_zero, Fin.last_zero, Dist.tv_self]
  | succ k ih =>
    intro z
    rw [Fin.sum_univ_castSucc]
    have hIH := ih (fun i => z i.castSucc)
    have htri :=
      Dist.tv_triangle (z 0) (z (Fin.last k).castSucc) (z (Fin.last (k + 1)))
    have hlast : z (Fin.last (k + 1)) = z (Fin.last k).succ := by
      rw [Fin.succ_last]
    rw [hlast] at htri
    exact le_trans htri (add_le_add hIH le_rfl)

end FiniteDeck
end Shufflemath