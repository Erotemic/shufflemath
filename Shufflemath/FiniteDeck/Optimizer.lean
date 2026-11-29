module

public import Shufflemath.FiniteDeck.EulerianBridge
public import Shufflemath.FiniteDeck.TerminalReset
public import Shufflemath.FiniteDeck.RiffleSchedule
public import Shufflemath.FiniteDeck.CostCertificate

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace Optimizer

/-!
# L4 — the bounded exact-TV optimizer for the 3-exchange + binary-riffle family

The L4 deliverable of the November 28 literature-informed handoff: the bounded
optimizer over the explicit **3-exchange + (r, s) binary-riffle schedules**
over the 50/49 split, with the *exact* product TV (E.4/E.5) as the model-specific
certificate budget.

The main results:

* `exactCertifiedBudget r s` — the exact-TV certified budget of the `(r, s)`
  schedule over the 50/49 split: the exact ideal three-round TV constant `q3`
  plus the exact product-TV scalar
  `productTVNum 50 49 (2^r) (2^s) / productTVDen 50 49 (2^r) (2^s)`.  This is
  the generic-alphabet form behind `rowTV_corrected_exactProductTV` (equal
  alphabets) and the 16+16 certificate `terminal_16_16_anyDeck`.
* `exactCertifiedBudget_16_16_lt` — the **selected candidate** (16 left + 16
  right binary riffles) is feasible under the exact-TV budget.
* `exactCertifiedBudget_feasible_ge_32` — **optimality vs the family**: any
  `(r, s)` with the exact budget below `1/1000` needs at least 32 total
  binary riffles.  This is a certificate-optimality statement over the
  exact-TV sufficient criterion, not an actual-minimum claim.
* `exactCertifiedBudget_feasible_at_32` — at total 32 the feasible split is
  unique: `(16, 16)`.
* `riffleSchedule_16_16_dominates_22_21` — the improved 32-riffle schedule is
  strictly cheaper than the original 43-riffle certificate (same certified
  class, `< 1/1000`).

The 43-riffle (22+21) certificate remains certified under the *collision*
sufficient bound (`terminal_22_21_anyDeck`, `CostCertificate.terminalBudget_feasible_ge_43`)
— the two are distinct criteria; the exact-TV certificate is strictly better.
Neither is a physical minimum claim.
-/

/-- The exact-TV certified budget of the `(r, s)` two-pile binary-riffle
    schedule over the 50/49 split: the exact three-round ideal TV constant
    `q3` plus the exact product TV scalar.  This is the model-specific
    certificate budget for the 16+16 certificate (`r = s = 16`, equal
    alphabets, `rowTV_corrected_exactProductTV`) and the generic-alphabet
    form behind it. -/
def exactCertifiedBudget (r s : Nat) : Rat :=
  q3 + (productTVNum 50 49 (2 ^ r) (2 ^ s) : Rat) / productTVDen 50 49 (2 ^ r) (2 ^ s)

/-- The first-marginal pushforward of a product law is the first marginal
    law: `(distProduct μ ν).map Prod.fst = μ`.  Fubini over the product
    univ: the mass at `x` is the sum over the second coordinate, which
    collapses to `μ(x)`. -/
theorem map_fst_distProduct {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] (μ : Dist α) (ν : Dist β) :
    (distProduct μ ν).map Prod.fst = μ := by
  ext x
  have hL : ((distProduct μ ν).map Prod.fst).weights x =
      (Finset.univ : Finset (α × β)).sum
        (fun p : α × β => (if Prod.fst p = x then Dist.mass (distProduct μ ν) p else 0)) :=
    Dist.map_mass_eq_univ_fiber (distProduct μ ν) Prod.fst x
  rw [hL]
  have hUniv : (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext q
    simp [Finset.mem_univ]
  rw [hUniv, Finset.sum_product]
  simp only [distProduct_mass]
  have inner : ∀ a : α,
      (∑ b ∈ (Finset.univ : Finset β), (if a = x then Dist.mass μ a * Dist.mass ν b else 0)) =
        (if a = x then Dist.mass μ a else 0) := by
    intro a
    by_cases ha : a = x
    · subst ha
      simp only [ite_true]
      rw [← Finset.mul_sum]
      have h1 : (∑ x ∈ (Finset.univ : Finset β), Dist.mass ν x) = 1 := by simp [Dist.sum_mass]
      rw [h1, mul_one]
    · simp [ha]
  rw [Finset.sum_congr rfl (fun a _ => inner a)]
  have hsingle : (∑ a ∈ (Finset.univ : Finset α), (if a = x then Dist.mass μ a else 0)) =
      (if x = x then Dist.mass μ x else 0) := by
    refine Finset.sum_eq_single (f := fun a => if a = x then Dist.mass μ a else 0) x ?_ ?_
    · intro b _ hb
      rw [ite_eq_right hb]
    · intro h
      exact (h (Finset.mem_univ x)).elim
  rw [ite_eq_left rfl] at hsingle
  exact hsingle

/-- The second-marginal pushforward of a product law is the second marginal
    law: `(distProduct μ ν).map Prod.snd = ν`.  Mirror of
    `map_fst_distProduct` (Fubini and the second-coordinate ite). -/
theorem map_snd_distProduct {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] [Nonempty α] [Nonempty β] (μ : Dist α) (ν : Dist β) :
    (distProduct μ ν).map Prod.snd = ν := by
  ext y
  have hL : ((distProduct μ ν).map Prod.snd).weights y =
      (Finset.univ : Finset (α × β)).sum
        (fun p : α × β => (if Prod.snd p = y then Dist.mass (distProduct μ ν) p else 0)) :=
    Dist.map_mass_eq_univ_fiber (distProduct μ ν) Prod.snd y
  rw [hL]
  have hUniv : (Finset.univ : Finset (α × β)) =
      (Finset.univ : Finset α) ×ˢ (Finset.univ : Finset β) := by
    ext q
    simp [Finset.mem_univ]
  rw [hUniv, Finset.sum_product]
  rw [Finset.sum_comm]
  simp only [distProduct_mass]
  have inner : ∀ b : β,
      (∑ a ∈ (Finset.univ : Finset α), (if b = y then Dist.mass μ a * Dist.mass ν b else 0)) =
        (if b = y then Dist.mass ν b else 0) := by
    intro b
    by_cases hb : b = y
    · subst hb
      simp only [ite_true]
      rw [← Finset.sum_mul]
      have h1 : (∑ x ∈ (Finset.univ : Finset α), Dist.mass μ x) = 1 := by simp [Dist.sum_mass]
      rw [h1, one_mul]
    · simp [hb]
  rw [Finset.sum_congr rfl (fun b _ => inner b)]
  have hsingle : (∑ b ∈ (Finset.univ : Finset β), (if b = y then Dist.mass ν b else 0)) =
      (if y = y then Dist.mass ν y else 0) := by
    refine Finset.sum_eq_single (f := fun b => if b = y then Dist.mass ν b else 0) y ?_ ?_
    · intro b _ hb
      rw [ite_eq_right hb]
    · intro h
      exact (h (Finset.mem_univ y)).elim
  rw [ite_eq_left rfl] at hsingle
  exact hsingle


/-- **The pushforward of the two-pile product law along the left coordinate is
    the left marginal pull-law.**  Mirror of `map_fst_distProduct` at the
    `twoPilePullLaw` level. -/
theorem twoPilePullLaw_map_fst (m n a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) :
    (twoPilePullLaw m n a b ha hb hm hn).map Prod.fst = BinaryStableSort.pullLaw m a ha hm := by
  unfold twoPilePullLaw
  exact map_fst_distProduct _ _

/-- **The pushforward of the two-pile product law along the right coordinate is
    the right marginal pull-law.** -/
theorem twoPilePullLaw_map_snd (m n a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hm : 0 < m) (hn : 0 < n) :
    (twoPilePullLaw m n a b ha hb hm hn).map Prod.snd = BinaryStableSort.pullLaw n b hb hn := by
  unfold twoPilePullLaw
  exact map_snd_distProduct _ _

/-- **The independent product of the two uniform laws equals the uniform law on
    the product type.**  Cardinality makes the two mass functions equal. -/
theorem distProduct_uniformDist_eq_uniformDist (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β] :
    distProduct (GSR.uniformDist α) (GSR.uniformDist β) = GSR.uniformDist (α × β) := by
  ext z
  change Dist.mass (distProduct (GSR.uniformDist α) (GSR.uniformDist β)) z =
    Dist.mass (GSR.uniformDist (α × β)) z
  have hL : Dist.mass (distProduct (GSR.uniformDist α) (GSR.uniformDist β)) z =
      (Fintype.card α : Rat)⁻¹ * (Fintype.card β : Rat)⁻¹ := by
    rw [distProduct_mass]
    rw [GSR.mass_uniformDist, GSR.mass_uniformDist]
  rw [hL, GSR.mass_uniformDist]
  have hcard : Fintype.card (α × β) = Fintype.card α * Fintype.card β := by
    simp [Fintype.card_prod]
  have hcα : (Fintype.card α : Rat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcβ : (Fintype.card β : Rat) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [hcard]
  field_simp
  simp

/-- **The exact product TV dominates the left (50-pile) marginal TV.**
    The two-pile product law is at least as far from the uniform product law
    as the left within-pile law is from the uniform permutation law — the
    first-marginal pushforward contraction.  This is coarse but structural —
    it needs no monotonicity argument — and is what the coarse half of the
    optimality proof stands on. -/
theorem productTV_ge_marginalTV_left (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Dist.tv (BinaryStableSort.pullLaw 50 a ha (by norm_num))
        (GSR.uniformDist (Equiv.Perm (Fin 50))) ≤
      (productTVNum 50 49 a b : Rat) / productTVDen 50 49 a b := by
  have hmap := Dist.tv_map_contraction
    (twoPilePullLaw 50 49 a b ha hb (by norm_num) (by norm_num))
    (distProduct (GSR.uniformDist (Equiv.Perm (Fin 50)))
      (GSR.uniformDist (Equiv.Perm (Fin 49)))) Prod.fst
  rw [twoPilePullLaw_map_fst, map_fst_distProduct] at hmap
  rw [distProduct_uniformDist_eq_uniformDist] at hmap
  have hscalar := productTV_eq_tv_product_pullLaw 50 49 a b ha hb (by norm_num) (by norm_num)
  rw [← hscalar] at hmap
  exact hmap

/-- **The exact product TV dominates the right (49-pile) marginal TV.**
    Mirror of `productTV_ge_marginalTV_left` (second-marginal pushforward). -/
theorem productTV_ge_marginalTV_right (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Dist.tv (BinaryStableSort.pullLaw 49 b hb (by norm_num))
        (GSR.uniformDist (Equiv.Perm (Fin 49))) ≤
      (productTVNum 50 49 a b : Rat) / productTVDen 50 49 a b := by
  have hmap := Dist.tv_map_contraction
    (twoPilePullLaw 50 49 a b ha hb (by norm_num) (by norm_num))
    (distProduct (GSR.uniformDist (Equiv.Perm (Fin 50)))
      (GSR.uniformDist (Equiv.Perm (Fin 49)))) Prod.snd
  rw [twoPilePullLaw_map_snd, map_snd_distProduct] at hmap
  rw [distProduct_uniformDist_eq_uniformDist] at hmap
  have hscalar := productTV_eq_tv_product_pullLaw 50 49 a b ha hb (by norm_num) (by norm_num)
  rw [← hscalar] at hmap
  exact hmap

/-- **The exact certified budget dominates the left (50-pile) marginal bound.**
    The exact budget is at least `q3` plus the left within-pile single-pile
    TV scalar. -/
theorem exactCertifiedBudget_ge_marginalTV_left (r s : Nat) :
    q3 + (localTVNum 50 (2 ^ r) : Rat) / localTVDen 50 (2 ^ r) ≤ exactCertifiedBudget r s := by
  have hmarg := productTV_ge_marginalTV_left (2 ^ r) (2 ^ s) (by positivity) (by positivity)
  have hlocal := localTV_eq_tv_pullLaw 50 (2 ^ r) (by positivity) (by norm_num)
  rw [← hlocal] at hmarg
  unfold exactCertifiedBudget
  linarith

/-- **The exact certified budget dominates the right (49-pile) marginal bound.**
    The exact budget is at least `q3` plus the right within-pile single-pile
    TV scalar. -/
theorem exactCertifiedBudget_ge_marginalTV_right (r s : Nat) :
    q3 + (localTVNum 49 (2 ^ s) : Rat) / localTVDen 49 (2 ^ s) ≤ exactCertifiedBudget r s := by
  have hmarg := productTV_ge_marginalTV_right (2 ^ r) (2 ^ s) (by positivity) (by positivity)
  have hlocal := localTV_eq_tv_pullLaw 49 (2 ^ s) (by positivity) (by norm_num)
  rw [← hlocal] at hmarg
  unfold exactCertifiedBudget
  linarith

/-- **The left-pile coarse bound (r ≤ 15).**  With at most 15 left riffles,
    the left (50-pile) single-pile exact-TV scalar alone blows the budget:
    `q3 + localTV(50, 2^r) ≥ 1/1000`.  Each of the 16 cases (`r = 0, …, 15`)
    is checked by `native_decide` on the closed Bayer–Diaconis scalar. -/
theorem localTV50_le_15_fails (r : Nat) (hr : r ≤ 15) :
    (1 / 1000 : Rat) ≤ q3 + (localTVNum 50 (2 ^ r) : Rat) / localTVDen 50 (2 ^ r) := by
  interval_cases r <;> native_decide

/-- **The right-pile coarse bound (s ≤ 15).**  Mirror of
    `localTV50_le_15_fails` for the 49-pile. -/
theorem localTV49_le_15_fails (s : Nat) (hs : s ≤ 15) :
    (1 / 1000 : Rat) ≤ q3 + (localTVNum 49 (2 ^ s) : Rat) / localTVDen 49 (2 ^ s) := by
  interval_cases s <;> native_decide

/-- **Feasible schedules need at least 16 left riffles.** -/
theorem exactCertifiedBudget_feasible_left {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000) :
    16 ≤ r := by
  by_contra hrnot
  have hr15 : r ≤ 15 := by omega
  have hmarg := exactCertifiedBudget_ge_marginalTV_left r s
  have thresh := localTV50_le_15_fails r hr15
  have hcontra : (1 / 1000 : Rat) ≤ exactCertifiedBudget r s := by linarith
  exact absurd h (not_lt_of_ge hcontra)

/-- **Feasible schedules need at least 16 right riffles.** -/
theorem exactCertifiedBudget_feasible_right {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000) :
    16 ≤ s := by
  by_contra hsnot
  have hs15 : s ≤ 15 := by omega
  have hmarg := exactCertifiedBudget_ge_marginalTV_right r s
  have thresh := localTV49_le_15_fails s hs15
  have hcontra : (1 / 1000 : Rat) ≤ exactCertifiedBudget r s := by linarith
  exact absurd h (not_lt_of_ge hcontra)

/-- **Optimality vs the family (total count).**  Any `(r, s)` with the exact
    budget below `1/1000` needs at least 32 total binary riffles — both piles
    need at least 16 riffles each.  This is a certificate-optimality statement
    over the exact-TV sufficient criterion, not an actual-minimum claim. -/
theorem exactCertifiedBudget_feasible_ge_32 {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000) :
    32 ≤ r + s := by
  have hr := exactCertifiedBudget_feasible_left h
  have hs := exactCertifiedBudget_feasible_right h
  omega

/-- **Optimality vs the family (unique 32-riffle split).**  At total 32 the
    feasible split is uniquely `(16, 16)` — the 16+16 schedule. -/
theorem exactCertifiedBudget_feasible_at_32 {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000)
    (h32 : r + s = 32) :
    r = 16 ∧ s = 16 := by
  have hr := exactCertifiedBudget_feasible_left h
  have hs := exactCertifiedBudget_feasible_right h
  omega

/-- **The selected candidate is feasible.**  The 16+16 schedule (32 total
    riffles) passes the exact-TV budget: `q3 + productTV(50,49,2^16,2^16) < 1/1000`.
    This is exactly the budget `terminal_16_16_anyDeck` closes. -/
theorem exactCertifiedBudget_16_16_lt : exactCertifiedBudget 16 16 < 1 / 1000 := by
  native_decide

/-- **The 16+16 (32-riffle) schedule dominates the 43-riffle certificate**
    whenever a riffle costs more than zero: it is strictly cheaper at the same
    certified class (`< 1/1000`).  Both certificates are sound; this is a
    comparison across the two certified budgets (exact TV vs collision
    bound), not a physical-minimum claim. -/
theorem riffleSchedule_16_16_dominates_22_21
    (c_exchange c_riffle : Rat) (_hc : 0 ≤ c_exchange) (hr : 0 < c_riffle) :
    (3 * c_exchange + 32 * c_riffle) < (3 * c_exchange + 43 * c_riffle) ∧
    exactCertifiedBudget 16 16 < 1 / 1000 ∧
    terminalBudget 22 21 < 1 / 1000 := by
  exact ⟨by linarith, exactCertifiedBudget_16_16_lt, terminalBudget_22_21_feasible⟩

/-- **The exact scalar optimum under the exact-TV-sufficient criterion.**
32 binary riffles are necessary (`exactCertifiedBudget_feasible_ge_32`) and
sufficient (the 16+16 witness); the total-riffle minimum is 32, attained
uniquely at the `(16, 16)` split — a certificate-optimality statement over the
exact-TV sufficient criterion, not an actual-minimum claim. -/
theorem exactCertifiedBudget_min_riffle_count :
    (∀ r s, exactCertifiedBudget r s < 1 / 1000 → 32 ≤ r + s) ∧
    (∃ r s, exactCertifiedBudget r s < 1 / 1000 ∧ r + s = 32 ∧ r = 16 ∧ s = 16) :=
  ⟨fun r s h => exactCertifiedBudget_feasible_ge_32 h,
    ⟨16, 16, exactCertifiedBudget_16_16_lt, by norm_num, rfl, rfl⟩⟩

end Optimizer
end FiniteDeck
end Shufflemath
