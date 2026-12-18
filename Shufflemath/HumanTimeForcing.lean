module

public import Shufflemath.TotalVariation
public import Shufflemath.GSR
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace HumanTime

/-!
# Forcing core: the support-based TV lower bound and the forcing theorem

This module formalizes the analytic core of the planner's forcing theorem
(`docs/planning/2026-12-17-joint-resource-bound-probe.md`): a deck law within
total variation `eps < 1 - 1/N` of the uniform law on the `N!` arrangements of
an `N`-element deck must have support strictly larger than `(N-1)!`.

Three ingredients:

1. **Support lower bound (Lemma A).** For any exact finite distribution `μ`,
   `tv μ uniform ≥ 1 - |supp μ| / card`: the overlap sum
   `∑ₓ min (mass μ x) (1/card)` is at most `|supp μ| · (1/card)`, because the
   mass vanishes off the support and every pointwise minimum is at most
   `1/card`. The bound is tight (a point mass attains equality).
2. **Forcing inequality.** On `Equiv.Perm β` (with
   `Fintype.card (Perm β) = N!` by `Fintype.card_perm`), `tv ≤ eps < 1 - 1/N`
   gives `|supp|/N! > 1/N`, i.e. `|supp| > N!/N = (N-1)!`.
3. **Merge monotonicity.** For any list `n₁..n_k` of positive part sizes with
   `k ≥ 2`, `∏ nⱼ! ≤ (total − 1)!`. The base case `a! · b! ≤ (a+b−1)!`
   inducts on `b` via `(b+1)! = (b+1)·b!` and `b+1 ≤ a+b`; the inductive step
   merges two parts, and `a!·b! ≤ (a+b)!`
   (`Nat.factorial_mul_factorial_dvd_factorial_add`) shows the product only
   grows toward the one-part maximum `N!`. The extremal proper partition is
   `(N−1, 1)`, with product `(N−1)!`.

Putting 2 and 3 together gives the **forcing theorem in confinement form**: no
proper factorial-product confinement `|supp μ| ≤ ∏ nⱼ!` is compatible with
`tv ≤ eps < 1 − 1/N`. In the planner's application the confinement cap comes
from the pulled-back active-set hypergraph (the confinement theorem itself is
still a paper theorem — its Lean formalization needs the position-map machinery
and is the next step), so feasibility forces its connectedness: some
riffle-able block must hold cards from different routing components.

All arithmetic is over exact naturals and rationals; no floating point.
-/

open Shufflemath.Dist Shufflemath.GSR

variable {alpha : Type*} [Fintype alpha] [Nonempty alpha] [DecidableEq alpha]

/-- **Support lower bound (Lemma A).** Every exact finite distribution is at
total variation distance at least `1 - |supp μ|/card` from the uniform law:
the overlap `∑ₓ min (mass μ x) (1/card)` is bounded by `|supp μ| · (1/card)`
pointwise (mass vanishes off the support, minima are at most `1/card`).
Tight: a point mass has overlap exactly `1/card`. -/
theorem tv_ge_one_sub_support_card_div_card (mu : Dist alpha) :
    Dist.tv mu (uniformDist alpha)
      ≥ 1 - (mu.weights.support.card : Rat) / (Fintype.card alpha : Rat) := by
  rw [tv_eq_one_sub_overlap]
  have hmin : (Finset.univ : Finset alpha).sum
      (fun x => min (mass mu x) (mass (uniformDist alpha) x))
      ≤ (mu.weights.support.card : Rat) / (Fintype.card alpha : Rat) := by
    calc (Finset.univ : Finset alpha).sum
          (fun x => min (mass mu x) (mass (uniformDist alpha) x))
      _ = (Finset.univ : Finset alpha).sum
          (fun x => min (mass mu x) (Fintype.card alpha : Rat)⁻¹) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [mass_uniformDist]
      _ ≤ (Finset.univ : Finset alpha).sum
          (fun x => if x ∈ mu.weights.support
            then (Fintype.card alpha : Rat)⁻¹ else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : x ∈ mu.weights.support
        · rw [ite_eq_left hx]
          exact min_le_right _ _
        · rw [ite_eq_right hx]
          have h0 : mass mu x = 0 := Finsupp.notMem_support_iff.mp hx
          rw [h0]
          exact min_le_left _ _
      _ = mu.weights.support.card • (Fintype.card alpha : Rat)⁻¹ := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const]
      _ = (mu.weights.support.card : Rat) / (Fintype.card alpha : Rat) := by
        rw [nsmul_eq_mul, div_eq_mul_inv]
  linarith

/-- **Forcing inequality.** A deck law on `Equiv.Perm β` (the `N!`
arrangements, `N = card β`) within total variation `eps < 1 - 1/N` of uniform
has support strictly larger than `(N-1)!`: Lemma A gives `1 - |supp|/N! ≤ tv
≤ eps < 1 - 1/N`, hence `|supp|/N! > 1/N`, i.e. `|supp| > N!/N = (N-1)!`.
Equivalently, any law with support at most `(N-1)!` — e.g. any law confined to
a proper partition of the deck — is at total variation at least `1 - 1/N` from
uniform. -/
theorem support_card_gt_factorial_pred_of_tv_le {beta : Type*}
    [Fintype beta] [DecidableEq beta] (hbeta : 0 < Fintype.card beta)
    (mu : Dist (Equiv.Perm beta)) (eps : Rat)
    (htv : Dist.tv mu (uniformDist (Equiv.Perm beta)) ≤ eps)
    (heps : eps < 1 - 1 / (Fintype.card beta : Rat)) :
    mu.weights.support.card > Nat.factorial (Fintype.card beta - 1) := by
  have hA : Dist.tv mu (uniformDist (Equiv.Perm beta))
      ≥ 1 - (mu.weights.support.card : Rat)
        / (Fintype.card (Equiv.Perm beta) : Rat) :=
    tv_ge_one_sub_support_card_div_card mu
  rw [Fintype.card_perm] at hA
  -- `1 - |supp|/N! ≤ tv ≤ eps < 1 - 1/N`, so `|supp|/N! > 1/N`.
  have h1 : (mu.weights.support.card : Rat)
      / (Nat.factorial (Fintype.card beta) : Rat)
      > 1 / (Fintype.card beta : Rat) := by
    linarith
  -- `N! = N · (N-1)!` for `N ≥ 1`.
  have hfact : (Nat.factorial (Fintype.card beta) : Rat)
      = (Fintype.card beta : Rat)
        * (Nat.factorial (Fintype.card beta - 1) : Rat) := by
    have hrec : Nat.factorial (Fintype.card beta)
        = Fintype.card beta * Nat.factorial (Fintype.card beta - 1) := by
      have hpred : Fintype.card beta - 1 + 1 = Fintype.card beta := by omega
      have h := Nat.factorial_succ (Fintype.card beta - 1)
      rw [hpred] at h
      exact h
    exact_mod_cast hrec
  have h3 : (mu.weights.support.card : Rat)
      > (Nat.factorial (Fintype.card beta - 1) : Rat) := by
    have hN0 : (Fintype.card beta : Rat) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp hbeta)
    have hfact0 : (Nat.factorial (Fintype.card beta) : Rat) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero _)
    calc (mu.weights.support.card : Rat)
        = ((mu.weights.support.card : Rat)
            / (Nat.factorial (Fintype.card beta) : Rat))
          * (Nat.factorial (Fintype.card beta) : Rat) := by
          field_simp
      _ > (1 / (Fintype.card beta : Rat))
          * (Nat.factorial (Fintype.card beta) : Rat) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (Nat.factorial (Fintype.card beta - 1) : Rat) := by
          rw [hfact]
          field_simp
  exact_mod_cast h3

/-- **Base merge inequality.** `a! · b! ≤ (a + b − 1)!` for positive `a`, `b`,
with equality when `min(a,b) = 1`: induct on `b`, using `(b+1)! = (b+1)·b!`
and `b + 1 ≤ a + b`. -/
lemma factorial_mul_factorial_le_factorial_pred_add (a : ℕ) (ha : 1 ≤ a) :
    ∀ b : ℕ, 1 ≤ b → a.factorial * b.factorial ≤ (a + b - 1).factorial := by
  intro b
  induction b with
  | zero => intro hb; omega
  | succ b ih =>
    intro hb
    cases b with
    | zero => simp
    | succ b =>
      have ih' := ih (by omega)
      calc a.factorial * (b + 1 + 1).factorial
          = (b + 2) * (a.factorial * (b + 1).factorial) := by
            rw [Nat.factorial_succ]
            ring
        _ ≤ (b + 2) * (a + (b + 1) - 1).factorial :=
            Nat.mul_le_mul_left _ ih'
        _ ≤ (a + (b + 1 + 1) - 1).factorial := by
            have h1 : b + 2 ≤ a + (b + 1) - 1 + 1 := by omega
            have h2 : a + (b + 1) - 1 + 1 = a + (b + 1 + 1) - 1 := by omega
            rw [← h2, Nat.factorial_succ]
            exact Nat.mul_le_mul_right _ h1

/-- **Merge monotonicity.** For any list of positive part sizes with at least
two parts, `∏ nⱼ! ≤ (total − 1)!`. Induction on the length: merging two parts
`a`, `b` into `a + b` multiplies the product by
`(a+b)!/(a!·b!) ≥ a+b ≥ 2` (`Nat.factorial_mul_factorial_dvd_factorial_add`),
so the product only grows toward the one-part maximum `N!`; the two-part case
is the base lemma. The extremal proper partition is `(N−1, 1)`, with product
`(N−1)!`. -/
theorem prod_factorial_le_factorial_pred_of_length_ge_two (ns : List ℕ)
    (hlen : 2 ≤ ns.length) (hpos : ∀ n ∈ ns, 1 ≤ n) :
    (ns.map Nat.factorial).prod ≤ Nat.factorial (ns.sum - 1) := by
  have aux : ∀ k : ℕ, ∀ ms : List ℕ, ms.length = k → 2 ≤ ms.length →
      (∀ n ∈ ms, 1 ≤ n) → (ms.map Nat.factorial).prod
        ≤ Nat.factorial (ms.sum - 1) := by
    intro k
    induction k with
    | zero => intro ms hlen h2 _; omega
    | succ k ih =>
      intro ms hlen h2 hpos
      cases ms with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen h2
        | cons b rest' =>
          cases rest' with
          | nil =>
            have ha : 1 ≤ a := hpos a (by simp)
            have hb : 1 ≤ b := hpos b (by simp)
            simpa using
              factorial_mul_factorial_le_factorial_pred_add a ha b hb
          | cons c rest'' =>
            -- merge `a` and `b` into `a + b`; the merged list is shorter
            have hlen2 : rest''.length + 3 = k + 1 := by
              simp only [List.length_cons] at hlen
              omega
            have hmerged : ((a + b) :: c :: rest'').length = k := by
              simp only [List.length_cons]
              omega
            have h2m : 2 ≤ ((a + b) :: c :: rest'').length := by
              simp only [List.length_cons]
              omega
            have hposm : ∀ n ∈ (a + b) :: c :: rest'', 1 ≤ n := by
              intro n hn
              have ha1 : 1 ≤ a := hpos a (by simp)
              have hc1 : 1 ≤ c := hpos c (by simp)
              simp only [List.mem_cons] at hn
              rcases hn with h | h | h
              · subst h; omega
              · subst h; exact hc1
              · exact hpos n (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
            have ihm := ih ((a + b) :: c :: rest'') hmerged h2m hposm
            calc ((a :: b :: c :: rest'').map Nat.factorial).prod
                = a.factorial
                  * (b.factorial * ((c :: rest'').map Nat.factorial).prod) := by
                  simp [List.map_cons, List.prod_cons]
              _ = (a.factorial * b.factorial)
                  * ((c :: rest'').map Nat.factorial).prod := by
                  rw [Nat.mul_assoc]
              _ ≤ (a + b).factorial
                  * ((c :: rest'').map Nat.factorial).prod :=
                  Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.factorial_pos _)
                    (Nat.factorial_mul_factorial_dvd_factorial_add a b))
              _ = (((a + b) :: c :: rest'').map Nat.factorial).prod := by
                  simp [List.map_cons, List.prod_cons]
              _ ≤ Nat.factorial (((a + b) :: c :: rest'').sum - 1) := ihm
              _ = Nat.factorial ((a :: b :: c :: rest'').sum - 1) := by
                  congr 1
                  simp only [List.sum_cons]
                  omega
  exact aux ns.length ns rfl hlen hpos

/-- **Forcing theorem (confinement form).** No proper factorial-product
confinement is compatible with total variation `eps < 1 - 1/N`: if a deck law's
support is capped by `∏ⱼ nⱼ!` over a partition `n₁..n_k` of `N` with
`k ≥ 2` positive parts, then `tv ≥ 1 − ∏ nⱼ!/N! ≥ 1 − 1/N > eps`. By the
confinement theorem (paper stage), the cap comes from the connected components
of the pulled-back active-set hypergraph, so a feasible schedule's hypergraph
is connected: some riffle-able block must hold cards from different routing
components. -/
theorem forcing_of_proper_confinement {beta : Type*} [Fintype beta] [DecidableEq beta]
    (hbeta : 0 < Fintype.card beta) {mu : Dist (Equiv.Perm beta)} {eps : Rat}
    (htv : Dist.tv mu (uniformDist (Equiv.Perm beta)) ≤ eps)
    (heps : eps < 1 - 1 / (Fintype.card beta : Rat))
    {ns : List ℕ} (hsum : ns.sum = Fintype.card beta)
    (hpos : ∀ n ∈ ns, 1 ≤ n) (hlen : 2 ≤ ns.length)
    (hsupp : mu.weights.support.card ≤ (ns.map Nat.factorial).prod) :
    False := by
  have hmerge :=
    prod_factorial_le_factorial_pred_of_length_ge_two ns hlen hpos
  rw [hsum] at hmerge
  have hgt := support_card_gt_factorial_pred_of_tv_le hbeta mu eps htv heps
  exact absurd (hsupp.trans hmerge) (Nat.not_le_of_gt hgt)

end HumanTime
end Shufflemath