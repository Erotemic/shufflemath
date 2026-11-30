module

public import Shufflemath.FiniteDeck.EulerianBridge
public import Shufflemath.FiniteDeck.TerminalReset
public import Shufflemath.FiniteDeck.RiffleSchedule
public import Shufflemath.FiniteDeck.CostCertificate

@[expose] public section

namespace Shufflemath
namespace FiniteDeck
namespace Optimizer

open FiniteDeck ProtocolCertificate RiffleSchedule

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
* `exactCertifiedBudget`/`collisionCertifiedBudget`/`riffleSchedule_direct_execution_tv_le_minBudget`/
  `riffleSchedule_direct_execution_tv_le_min_clipped`/`riffleSchedule_direct_execution_cost` —
  the per-candidate soundness surface: for **every** `(r, s)` split and **every**
  deterministic start, the costed `riffleSchedule 99 50 … r s` schedule lands within
  the exact-TV certified budget (and, as a coarser sufficient criterion, the
  collision certified budget) of the uniform deck, with the operational cost
  `3 * c_exchange + (r * c_left + s * c_right)`. The min of the two exact budgets
  (and the `≤ 1` clip) is the honest per-candidate certified budget.
* `bestCandidate_schedule_tv_cost` / `boundedFamily_16_16_operational_certificate` —
  the fold-selected candidate's operational certificate: cost + TV bound for
  every deterministic start, not just the reference start.
* `weighted_cost_ge_16_16` / `weighted_cost_strict_of_ne` — weighted cost
  comparison: every feasible candidate costs at least (16, 16); strict when the
  candidate differs and both pile costs are positive.
* `collisionCertifiedBudget_eq_terminalBudget` / `collision_weighted_cost_ge_min` /
  `collision_witness_choice` — the collision (sufficient-bound) family: the two
  43-total pairs are the weighted-cost minimum; the extra step goes to the
  cheaper pile.
* `candBetterCost` / `pickCost` / `foldBestCost` / `bestCandidateCost` /
  `foldBestCost_spec` / `bestCandidateCost_feas_le` — the weighted-cost fold
  proper (guide §2.1), generic in `(cost, feas)`; the equal-cost fold `foldBest`
  is the specialization at `(optCost, optCertified)`.
* `bestCandidateCost_16_16` — over `boundedFamily T`, the weighted fold
  returns a feasible candidate whose weighted cost is
  `16*cL + 16*cR` (the (16,16) witness's).
* `paretoDominates` / `paretoFrontierCond` / `paretoFrontier` — the compiled
  Pareto frontier over the bounded family (guide §2.1): candidates not strictly
  dominated on the scalar keys `(optCost, exactCertifiedBudget)`; membership
  via `List.mem_filter`/`List.any`.  `paretoFrontier_mem`/`mem_paretoFrontier`/
  `paretoFrontier_sublist`/`paretoFrontier_iff` certify the frontier exactly
  the non-dominated part of the family.  Full evaluation at production sizes
  is impractical in-Lean (each comparison costs a product-TV evaluation); the
  executable exhaustive frontier remains the Python evaluator.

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

/-- The collision-sufficient certified budget of the `(r, s)` two-pile
    binary-riffle schedule: the exact three-round ideal TV constant `q3` plus
    the collision sufficient bound `choose(50,2)/2^r + choose(49,2)/2^s`,
    the coarse union bound carried by `rowTV_correctedU_collision` /
    `terminal_22_21_anyDeck`-style certificates. -/
def collisionCertifiedBudget (r s : Nat) : Rat :=
  q3 + ((Nat.choose 50 2 : Rat) / (2 ^ r : Nat) + (Nat.choose 49 2 : Rat) / (2 ^ s : Nat))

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

/-- **Weighted-optimality.**  For nonnegative riffle costs, every feasible
    candidate costs at least the 16+16 schedule in the weighted model
    `16 * c_left + 16 * c_right ≤ r * c_left + s * c_right` (feasibility implies
    `r ≥ 16` and `s ≥ 16`).  This is the cost comparison the bounded family
    feeds the weighted optimizer — the fold's equal-unit cost is the special
    case `c_left = c_right = 1`. -/
theorem weighted_cost_ge_16_16 {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000)
    (c_left c_right : Rat) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    16 * c_left + 16 * c_right ≤ r * c_left + s * c_right := by
  have h1 := exactCertifiedBudget_feasible_left h
  have h2 := exactCertifiedBudget_feasible_right h
  have h3 : (16 : Rat) * c_left ≤ r * c_left := by
    have hle : (16 : Rat) ≤ r := by exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hle hl
  have h4 : (16 : Rat) * c_right ≤ s * c_right := by
    have hle : (16 : Rat) ≤ s := by exact_mod_cast h2
    exact mul_le_mul_of_nonneg_right hle hr
  linarith

/-- **Strict weighted-optimality.**  When both pile riffle costs are strictly
    positive and the candidate differs from (16, 16), its weighted cost is
    strictly larger — the 16+16 schedule is the unique weighted-cost minimum
    among feasible candidates. -/
theorem weighted_cost_strict_of_ne {r s : Nat} (h : exactCertifiedBudget r s < 1 / 1000)
    (c_left c_right : Rat) (hl : 0 < c_left) (hr : 0 < c_right)
    (hrs : ¬ (r = 16 ∧ s = 16)) :
    16 * c_left + 16 * c_right < r * c_left + s * c_right := by
  have h1 := exactCertifiedBudget_feasible_left h
  have h2 := exactCertifiedBudget_feasible_right h
  have h16l : (16 : Rat) ≤ r := by exact_mod_cast h1
  have h16r : (16 : Rat) ≤ s := by exact_mod_cast h2
  have hgt : (16 : Rat) < r ∨ (16 : Rat) < s := by
    by_contra hcontra
    push Not at hcontra
    have : r ≤ 16 ∧ s ≤ 16 := by exact_mod_cast hcontra
    have hboth : r = 16 ∧ s = 16 := by omega
    exact hrs hboth
  rcases hgt with hgt_l | hgt_r
  · have hleft : (16 : Rat) * c_left < r * c_left := mul_lt_mul_of_pos_right hgt_l hl
    have hle_r : (16 : Rat) * c_right ≤ s * c_right := mul_le_mul_of_nonneg_right h16r (by exact le_of_lt hr)
    linarith
  · have hright : (16 : Rat) * c_right < s * c_right := mul_lt_mul_of_pos_right hgt_r hr
    have hle_l : (16 : Rat) * c_left ≤ r * c_left := mul_le_mul_of_nonneg_right h16l (by exact le_of_lt hl)
    linarith

/-- **The collision certified budget is the terminal collision budget.**
    `collisionCertifiedBudget r s` (this module's per-candidate collision form)
    and `terminalBudget r s` (`CostCertificate`'s equal-unit certified budget)
    are the same scalar: the ideal three-round constant `q3` plus
    `C(50,2)/2^r + C(49,2)/2^s`. -/
theorem collisionCertifiedBudget_eq_terminalBudget (r s : Nat) :
    collisionCertifiedBudget r s = terminalBudget r s := by
  unfold collisionCertifiedBudget terminalBudget collisionBudget
    leftCollisionBudget rightCollisionBudget
  norm_num [Nat.choose, Nat.factorial]

/-- **Weighted collision minimum.**  Every candidate feasible under the collision
    budget costs at least `min (21·cL + 22·cR) (22·cL + 21·cR)` in riffle units —
    the weighted minimum is attained at one of the two 43-total pairs, assigning
    the extra step to the cheaper pile. -/
theorem collision_weighted_cost_ge_min (r s : Nat)
    (h : collisionCertifiedBudget r s < 1 / 1000)
    (c_left c_right : Rat) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    min ((21 : Rat) * c_left + 22 * c_right) ((22 : Rat) * c_left + 21 * c_right) ≤
      r * c_left + s * c_right := by
  have hfe : terminalBudget r s < 1 / 1000 := collisionCertifiedBudget_eq_terminalBudget r s ▸ h
  have hr21 := terminalBudget_feasible_left hfe
  have hs21 := terminalBudget_feasible_right hfe
  have h43 := terminalBudget_feasible_ge_43 hfe
  have h16l : (21 : Rat) ≤ r := by exact_mod_cast hr21
  have h16r : (21 : Rat) ≤ s := by exact_mod_cast hs21
  by_cases h21 : r = 21
  · -- r = 21: r + s ≥ 43 → s ≥ 22
    have hs22 : 22 ≤ s := by omega
    have hR : (22 : Rat) ≤ s := by exact_mod_cast hs22
    have h1 : (21 : Rat) * c_left ≤ r * c_left := mul_le_mul_of_nonneg_right h16l hl
    have h2 : (22 : Rat) * c_right ≤ s * c_right := mul_le_mul_of_nonneg_right hR hr
    have hle : (21 : Rat) * c_left + 22 * c_right ≤ r * c_left + s * c_right := by linarith
    exact le_trans (min_le_left _ _) hle
  · -- r ≥ 22: (22, 21) dominates (21, 22) in the weighted sense
    have hr22 : 22 ≤ r := by omega
    have h2L : (22 : Rat) ≤ r := by exact_mod_cast hr22
    have h1 : (22 : Rat) * c_left ≤ r * c_left := mul_le_mul_of_nonneg_right h2L hl
    have h2 : (21 : Rat) * c_right ≤ s * c_right := mul_le_mul_of_nonneg_right h16r hr
    have hle : (22 : Rat) * c_left + 21 * c_right ≤ r * c_left + s * c_right := by linarith
    exact le_trans (min_le_right _ _) hle

/-- **Weighted witness choice.**  Between the two 43-total feasible pairs,
    (22, 21) is cheaper than (21, 22) exactly when the left pile is cheaper —
    the extra step goes to the cheaper pile. -/
theorem collision_witness_choice (c_left c_right : Rat) :
    (22 * c_left + 21 * c_right < 21 * c_left + 22 * c_right) ↔ c_left < c_right := by
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- **The selected candidate is feasible.**  The 16+16 schedule (32 total
    riffles) passes the exact-TV budget: `q3 + productTV(50,49,2^16,2^16) < 1/1000`.
    This is exactly the budget `terminal_16_16_anyDeck` closes. -/
theorem exactCertifiedBudget_16_16_lt : exactCertifiedBudget 16 16 < 1 / 1000 := by
  native_decide

/-- **The §4.4 simple scalar (N = 99, m = 50, n = 49).**  The operative
projected pre-cut bound of the two-pile random-size coupling: the per-pile
sum `(m + n)/(4·2^16) = 99/(4·2^16)` plus the exact product TV at post
`v = z = 17` stays below `1/1000`.  Exact numeric fact, certified by
`native_decide`; the value matches the guide's exact-computation
(≈ 0.000817193563441, the "simple scalar" of the §4.4 witness). -/
theorem projectedPreError_simple_scalar_99_50_49 :
    (99 / (4 * (2 ^ 16 : Rat)) + (productTVNum 50 49 (2 ^ 17) (2 ^ 17) : Rat) /
      productTVDen 50 49 (2 ^ 17) (2 ^ 17)) < 1 / 1000 := by
  native_decide

/-- **Per-candidate execution bound — exact TV.**  For **every** `(r, s)` split,
    applying the costed operational schedule to a deterministic 99-card start
    lands within `exactCertifiedBudget r s` of the uniform deck — the
    threshold-free per-candidate soundness the bounded optimizer relies on.
    This is the operational (direct-execution) form of the kernel row bound
    `rowTV_correctedU_exactProductTV` in `TerminalReset`, instantiated through
    the L1 `apply`→`run` collapse: `kernelOfCosted` + `leftRightsComposite_eq_correctedU`
    + `apply_comp_S3_eq_apply_run_S3`. -/
theorem riffleSchedule_direct_execution_tv_le_exactBudget (d : Deck 99) (r s : Nat)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr r s)))
      (GSR.uniformDist (Deck 99)) ≤ exactCertifiedBudget r s := by
  rw [kernelOfCosted_riffleSchedule, leftRightsComposite_eq_correctedU]
  rw [apply_comp_S3_eq_apply_run_S3]
  simp only [exactCertifiedBudget]
  rw [add_comm]
  apply TerminalReset.terminal_anyDeck_eval_eval_le_row_bound
  exact fun (x : Deck 99) =>
    TerminalReset.rowTV_correctedU_exactProductTV x (2 ^ r) (2 ^ s) (by positivity) (by positivity)

/-- **Per-candidate execution bound — collision budget.**  The same direct-execution
    form under the collision sufficient bound.  The 16+16 and 22+21 certified
    certificates are both instances of this bound; the exact-TV budget
    (`riffleSchedule_direct_execution_tv_le_exactBudget`) is the tighter
    criterion and is what the bounded-family fold optimizes. -/
theorem riffleSchedule_direct_execution_tv_le_collisionBudget (d : Deck 99) (r s : Nat)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr r s)))
      (GSR.uniformDist (Deck 99)) ≤ collisionCertifiedBudget r s := by
  rw [kernelOfCosted_riffleSchedule, leftRightsComposite_eq_correctedU]
  rw [apply_comp_S3_eq_apply_run_S3]
  simp only [collisionCertifiedBudget]
  rw [add_comm]
  apply TerminalReset.terminal_anyDeck_eval_eval_le_row_bound
  exact fun (x : Deck 99) =>
    TerminalReset.rowTV_correctedU_collision x (2 ^ r) (2 ^ s) (by positivity) (by positivity)

/-- **Per-candidate cost equality.**  The costed operational schedule — the one
    whose direct-execution TV is bounded by the per-candidate budgets above —
    costs exactly `3 * c_exchange + r * c_left + s * c_right`.  This is the
    `riffleSchedule_cost` export attached to the L4 candidate soundness pair
    (cost + TV), kept explicit so the bounded optimizer can consume the
    per-candidate cost without unfolding `riffleSchedule` itself. -/
theorem riffleSchedule_direct_execution_cost (r s : Nat)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    CostedKernel.protocolCost (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
      TerminalReset.S c_exchange c_left c_right hc hl hr r s) =
      3 * c_exchange + (r * c_left + s * c_right) :=
  riffleSchedule_cost 99 50 (by norm_num) (by norm_num) (by norm_num) TerminalReset.S
    c_exchange c_left c_right hc hl hr r s

/-- **Both criteria hold at once — the per-candidate TV is bounded by the budget
    min.** The exact-TV and collision budgets are both certified sound upper
    bounds for the same operational schedule; `min` is the sharper of the two
    and is the certified-budget form the bounded optimizer can consume. -/
theorem riffleSchedule_direct_execution_tv_le_minBudget (d : Deck 99) (r s : Nat)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr r s)))
      (GSR.uniformDist (Deck 99)) ≤
      min (exactCertifiedBudget r s) (collisionCertifiedBudget r s) := by
  exact le_min (riffleSchedule_direct_execution_tv_le_exactBudget d r s c_exchange c_left c_right hc hl hr)
    (riffleSchedule_direct_execution_tv_le_collisionBudget d r s c_exchange c_left c_right hc hl hr)

/-- **Clipped min-budget — the certified soundness bound whenever either criterion
    exceeds 1.**  TV is always `≤ 1`, so the honest per-candidate certified budget
    is `min 1 (min exactBudget collisionBudget)`: the sharper of the two stated
    sound bounds, clipped to the TV cap. -/
theorem riffleSchedule_direct_execution_tv_le_min_clipped (d : Deck 99) (r s : Nat)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr r s)))
      (GSR.uniformDist (Deck 99)) ≤
      min 1 (min (exactCertifiedBudget r s) (collisionCertifiedBudget r s)) := by
  exact le_min (Dist.tv_le_one _ _)
    (riffleSchedule_direct_execution_tv_le_minBudget d r s c_exchange c_left c_right hc hl hr)

/-- **The exact-TV per-candidate certificate reproduces the 16+16 direct-execution
    certificate.** -/
theorem riffleSchedule_16_16_direct_execution_tv_le_exactBudget (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
        (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
          TerminalReset.S c_exchange c_left c_right hc hl hr 16 16)))
      (GSR.uniformDist (Deck 99)) ≤ exactCertifiedBudget 16 16 :=
  riffleSchedule_direct_execution_tv_le_exactBudget d 16 16 c_exchange c_left c_right hc hl hr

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

/-- A weighted-candidate order for the parameterized fold (guide §2.1):
cheaper wins; at equal cost the lexicographically smaller pair wins — the same
tie-break shape as `candBetter`; `optCost`/`optCertified` are the equal-cost
specialization. -/
def candBetterCost (cost : Nat × Nat → Nat) (c b : Nat × Nat) : Prop :=
  cost c < cost b ∨ (cost c = cost b ∧ (c.1 < b.1 ∨ (c.1 = b.1 ∧ c.2 < b.2)))

instance (cost : Nat × Nat → Nat) (c b : Nat × Nat) :
    Decidable (candBetterCost cost c b) :=
  inferInstanceAs (Decidable (cost c < cost b ∨
    (cost c = cost b ∧ (c.1 < b.1 ∨ (c.1 = b.1 ∧ c.2 < b.2)))))

/-- Weighted fold accumulator: replaces `pick` with a parameterized cost and
feasibility predicate (`optCertified`/`optCost` are the equal-cost
specializations). -/
def pickCost (cost : Nat × Nat → Nat) (feas : Nat × Nat → Prop)
    [DecidablePred feas] (acc : Option (Nat × Nat)) (c : Nat × Nat) : Option (Nat × Nat) :=
  match acc with
  | none => if feas c then some c else none
  | some b => if feas c ∧ candBetterCost cost c b then some c else some b

/-- The weighted fold-based selection over a candidate list (weighted `pick`
carrying an explicit accumulator). -/
def foldBestCost (cost : Nat × Nat → Nat) (feas : Nat × Nat → Prop)
    [DecidablePred feas] :
    List (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | [], acc => acc
  | c :: rest, acc => foldBestCost cost feas rest (pickCost cost feas acc c)

/-- The weighted fold selection over a candidate list. -/
def bestCandidateCost (cost : Nat × Nat → Nat) (feas : Nat × Nat → Prop)
    [DecidablePred feas] (cs : List (Nat × Nat)) : Option (Nat × Nat) :=
  foldBestCost cost feas cs none

/-- The weighted comparison bound: `candBetterCost` implies weak cost comparison. -/
private theorem candBetterCost_le (cost : Nat × Nat → Nat) (c b : Nat × Nat)
    (h : candBetterCost cost c b) : cost c ≤ cost b := by
  rcases h with h1 | ⟨h2, _⟩
  · exact Nat.le_of_lt h1
  · exact Nat.le_of_eq h2

/-- The weighted comparison non-strict bound. -/
private theorem candBetterCost_not_le (cost : Nat × Nat → Nat) (c b : Nat × Nat)
    (h : ¬ candBetterCost cost c b) : cost b ≤ cost c := by
  by_contra hlt
  push_neg at hlt
  exact absurd (Or.inl hlt) h

/-- **Fold soundness.**  Starting from a certified accumulator (vacuous when
it is `none`), the result of folding `pickCost cost feas` over `cs` is (if `some`) a
certified candidate in `acc.toList ++ cs` whose cost is at most that of every
certified candidate in `acc.toList ++ cs`. -/
theorem foldBestCost_spec (cost : Nat × Nat → Nat) (feas : Nat × Nat → Prop) [DecidablePred feas] (cs : List (Nat × Nat)) (acc : Option (Nat × Nat))
    (hacc_feas : ∀ a, acc = some a → feas a) :
    ∀ x, foldBestCost cost feas cs acc = some x →
      x ∈ acc.toList ++ cs ∧ feas x ∧
      ∀ b, b ∈ acc.toList ++ cs → feas b → cost x ≤ cost b := by
  induction cs generalizing acc hacc_feas with
  | nil =>
    intro x h
    cases acc with
    | none =>
      simp only [foldBestCost] at h
      cases h
    | some a =>
      simp only [foldBestCost] at h
      injection h with h'
      subst h'
      have hf : feas a := hacc_feas a rfl
      refine ⟨by simp, hf, ?_⟩
      intro b hb _
      simp only [Option.toList_some, List.append_nil, List.mem_singleton] at hb
      subst hb
      exact le_refl _
  | cons c rest ih =>
    intro x h
    simp only [foldBestCost] at h
    cases acc with
    | none =>
      by_cases hcert : feas c
      · simp only [pickCost, hcert, ite_true] at h
        have hh := ih (some c)
          (fun a' h' => by cases h'; exact hcert)
          x h
        refine ⟨by
          have hh1 : x ∈ (some c).toList ++ rest := hh.1
          rw [Option.toList_some] at hh1
          have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
          simp only [Option.toList_none, List.nil_append]
          exact hh2, hh.2.1, ?_⟩
        intro b hb hb_cert
        simp only [Option.toList_none, List.nil_append] at hb
        rw [List.mem_cons] at hb
        rcases hb with (hbc | hr)
        · have hb_mem : c ∈ (some c).toList ++ rest := by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl
          have hle : cost x ≤ cost c := hh.2.2 c hb_mem hcert
          rwa [← hbc] at hle
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert
      · simp only [pickCost, hcert, ite_false] at h
        have hh := ih none (by simp) x h
        refine ⟨by
          have hh1 : x ∈ none.toList ++ rest := hh.1
          simp only [Option.toList_none, List.nil_append] at hh1
          simp only [Option.toList_none, List.nil_append]
          exact List.mem_cons_of_mem _ hh1, hh.2.1, ?_⟩
        intro b hb hb_cert
        simp only [Option.toList_none, List.nil_append] at hb
        rw [List.mem_cons] at hb
        rcases hb with (hbc | hr)
        · rw [hbc] at hb_cert
          exact absurd hb_cert hcert
        · exact hh.2.2 b hr hb_cert
    | some a =>
      by_cases hcond : feas c ∧ candBetterCost cost c a
      · simp only [pickCost, hcond, and_true, ite_true] at h
        have hf : feas c := hcond.1
        have hh := ih (some c)
          (fun a' h' => by cases h'; exact hf)
          x h
        refine ⟨by
          have hh1 : x ∈ (some c).toList ++ rest := hh.1
          rw [Option.toList_some] at hh1
          have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
          rw [Option.toList_some, List.mem_append]
          exact Or.inr hh2, hh.2.1, ?_⟩
        intro b hb hb_cert
        rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
        rcases hb with (hxa | (hxc | hr))
        · -- b = a: rewrite goal cost x ≤ cost b  ->  cost x ≤ cost a
          rw [hxa]
          have hle1 : cost x ≤ cost c := hh.2.2 c (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) hf
          exact hle1.trans (candBetterCost_le cost c a hcond.2)
        · -- b = c: rewrite goal cost x ≤ cost b  ->  cost x ≤ cost c
          rw [hxc]
          exact hh.2.2 c (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) hf
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert
      · simp only [pickCost, hcond, ite_false] at h
        have hh := ih (some a) hacc_feas x h
        refine ⟨by
          have hh1 : x ∈ (some a).toList ++ rest := hh.1
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hh1
          rw [Option.toList_some, List.mem_append, List.mem_singleton]
          rw [List.mem_cons]
          rcases hh1 with (hxa | hr)
          · exact Or.inl hxa
          · exact Or.inr (Or.inr hr), hh.2.1, ?_⟩
        intro b hb hb_cert
        rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
        rcases hb with (hxa | (hxc | hr))
        · -- b = a: rewrite goal cost x ≤ cost b  ->  cost x ≤ cost a
          rw [hxa]
          exact hh.2.2 a (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) (hacc_feas a rfl)
        · by_cases hc : feas c
          · have hnot : ¬ candBetterCost cost c a := by
              intro h
              exact hcond ⟨hc, h⟩
            have hle : cost a ≤ cost c := candBetterCost_not_le cost c a hnot
            have hle_a : cost x ≤ cost a := hh.2.2 a (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inl rfl) (hacc_feas a rfl)
            have hle_c : cost x ≤ cost c := hle_a.trans hle
            rwa [← hxc] at hle_c
          · rw [hxc] at hb_cert
            exact absurd hb_cert hc
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert

/-! ### Bounded-family fold selection + soundness (F.4)

The F.4 certificate: the bounded candidate family `boundedFamily T` is the
explicit executable list of `(r, s)` splits with `r + s ≤ T` (numeric params
only, no dependence on deck types); `pick`/`foldBest` is the deterministic
fold-based selection that keeps the cost-minimal certified candidate (the
deterministic tie-break: at equal cost, the lexicographically smaller pair).
`foldBest_spec` proves the fold's soundness — the result of the fold is (if
`some`) a certified candidate in the accumulated list, whose cost is at most
that of every certified candidate in that list. The selected-candidate fact —
the bounded family's fold-selected candidate is the 16+16 split — is proved
analytically from the feasibility bounds (r, s ≥ 16) + the fold soundness +
the certified-16+16 witness (cost 35). -/

/-- Estimated cost units of a candidate in the equal-cost scalar model:
3 exchanges + `(r + s)` binary riffles. -/
def optCost (c : Nat × Nat) : Nat := 3 + c.1 + c.2

/-- The certified-budget predicate on a candidate. -/
def optCertified (c : Nat × Nat) : Prop :=
  exactCertifiedBudget c.1 c.2 < 1 / 1000

instance (c : Nat × Nat) : Decidable (optCertified c) :=
  inferInstanceAs (Decidable (exactCertifiedBudget c.1 c.2 < 1 / 1000))

/-- The bounded candidate family: every `(r, s)` with `r + s ≤ T` — the
executable enumeration (numeric params only, no dependence on deck types). -/
def boundedFamily (T : Nat) : List (Nat × Nat) :=
  (List.range (T + 1)).flatMap fun r =>
    (List.range (T + 1 - r)).map fun s => (r, s)

/-- A better-candidate order: cheaper wins; at equal cost the
lexicographically smaller pair wins (deterministic). -/
def candBetter (c b : Nat × Nat) : Prop :=
  optCost c < optCost b ∨ (optCost c = optCost b ∧ (c.1 < b.1 ∨ (c.1 = b.1 ∧ c.2 < b.2)))

instance (c b : Nat × Nat) : Decidable (candBetter c b) :=
  inferInstanceAs (Decidable (optCost c < optCost b ∨
    (optCost c = optCost b ∧ (c.1 < b.1 ∨ (c.1 = b.1 ∧ c.2 < b.2)))))

/-- The fold accumulator. -/
def pick (acc : Option (Nat × Nat)) (c : Nat × Nat) : Option (Nat × Nat) :=
  match acc with
  | none => if optCertified c then some c else none
  | some b => if optCertified c ∧ candBetter c b then some c else some b

/-- The explicit fold-based selection over a candidate list, carrying an
initial accumulator. -/
def foldBest : List (Nat × Nat) → Option (Nat × Nat) → Option (Nat × Nat)
  | [], acc => acc
  | c :: rest, acc => foldBest rest (pick acc c)

/-- The explicit fold-based selection over a candidate list. -/
def bestCandidate (cs : List (Nat × Nat)) : Option (Nat × Nat) :=
  foldBest cs none

private theorem candBetter_le (c b : Nat × Nat) (h : candBetter c b) :
    optCost c ≤ optCost b := by
  rcases h with h1 | ⟨h2, _⟩
  · exact Nat.le_of_lt h1
  · exact Nat.le_of_eq h2

private theorem candBetter_not_le (c b : Nat × Nat) (h : ¬ candBetter c b) :
    optCost b ≤ optCost c := by
  by_contra hlt
  push_neg at hlt
  exact absurd (Or.inl hlt) h

/-- A candidate of the bounded family is in it. -/
theorem boundedFamily_mem {T r s : Nat} (h : r + s ≤ T) : (r, s) ∈ boundedFamily T := by
  unfold boundedFamily
  have hr : r < T + 1 := by omega
  have hsr : s < T + 1 - r := by omega
  apply List.mem_flatMap.mpr
  exact ⟨r, List.mem_range.mpr hr, by
    apply List.mem_map.mpr
    exact ⟨s, List.mem_range.mpr hsr, by rfl⟩⟩

/-- Every candidate in the bounded family is within the bound. -/
theorem boundedFamily_mem_iff {T r s : Nat} :
    (r, s) ∈ boundedFamily T ↔ r + s ≤ T := by
  constructor
  · intro h
    simp only [boundedFamily, List.mem_flatMap] at h
    obtain ⟨r', hr', h'⟩ := h
    simp only [List.mem_map] at h'
    obtain ⟨s', hs', h''⟩ := h'
    have h_r : r' = r := by
      have := congrArg Prod.fst h''
      simpa using this
    have h_s : s' = s := by
      have := congrArg Prod.snd h''
      simpa using this
    have hrs : s < T + 1 - r := by
      have hrs' : s' < T + 1 - r' := List.mem_range.mp hs'
      rw [h_s, h_r] at hrs'
      exact hrs'
    omega
  · exact boundedFamily_mem

/-- **Fold soundness.**  Starting from a certified accumulator (vacuous when
it is `none`), the result of folding `pick` over `cs` is (if `some`) a
certified candidate in `acc.toList ++ cs` whose cost is at most that of every
certified candidate in `acc.toList ++ cs`. -/
theorem foldBest_spec (cs : List (Nat × Nat)) (acc : Option (Nat × Nat))
    (hacc_feas : ∀ a, acc = some a → optCertified a) :
    ∀ x, foldBest cs acc = some x →
      x ∈ acc.toList ++ cs ∧ optCertified x ∧
      ∀ b, b ∈ acc.toList ++ cs → optCertified b → optCost x ≤ optCost b := by
  induction cs generalizing acc hacc_feas with
  | nil =>
    intro x h
    cases acc with
    | none =>
      simp only [foldBest] at h
      cases h
    | some a =>
      simp only [foldBest] at h
      injection h with h'
      subst h'
      have hf : optCertified a := hacc_feas a rfl
      refine ⟨by simp, hf, ?_⟩
      intro b hb _
      simp only [Option.toList_some, List.append_nil, List.mem_singleton] at hb
      subst hb
      exact le_refl _
  | cons c rest ih =>
    intro x h
    simp only [foldBest] at h
    cases acc with
    | none =>
      by_cases hcert : optCertified c
      · simp only [pick, hcert, ite_true] at h
        have hh := ih (some c)
          (fun a' h' => by cases h'; exact hcert)
          x h
        refine ⟨by
          have hh1 : x ∈ (some c).toList ++ rest := hh.1
          rw [Option.toList_some] at hh1
          have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
          simp only [Option.toList_none, List.nil_append]
          exact hh2, hh.2.1, ?_⟩
        intro b hb hb_cert
        simp only [Option.toList_none, List.nil_append] at hb
        rw [List.mem_cons] at hb
        rcases hb with (hbc | hr)
        · have hb_mem : c ∈ (some c).toList ++ rest := by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl
          have hle : optCost x ≤ optCost c := hh.2.2 c hb_mem hcert
          rwa [← hbc] at hle
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert
      · simp only [pick, hcert, ite_false] at h
        have hh := ih none (by simp) x h
        refine ⟨by
          have hh1 : x ∈ none.toList ++ rest := hh.1
          simp only [Option.toList_none, List.nil_append] at hh1
          simp only [Option.toList_none, List.nil_append]
          exact List.mem_cons_of_mem _ hh1, hh.2.1, ?_⟩
        intro b hb hb_cert
        simp only [Option.toList_none, List.nil_append] at hb
        rw [List.mem_cons] at hb
        rcases hb with (hbc | hr)
        · rw [hbc] at hb_cert
          exact absurd hb_cert hcert
        · exact hh.2.2 b hr hb_cert
    | some a =>
      by_cases hcond : optCertified c ∧ candBetter c a
      · simp only [pick, hcond, and_true, ite_true] at h
        have hf : optCertified c := hcond.1
        have hh := ih (some c)
          (fun a' h' => by cases h'; exact hf)
          x h
        refine ⟨by
          have hh1 : x ∈ (some c).toList ++ rest := hh.1
          rw [Option.toList_some] at hh1
          have hh2 : x ∈ c :: rest := by rwa [List.singleton_append] at hh1
          rw [Option.toList_some, List.mem_append]
          exact Or.inr hh2, hh.2.1, ?_⟩
        intro b hb hb_cert
        rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
        rcases hb with (hxa | (hxc | hr))
        · -- b = a: rewrite goal optCost x ≤ optCost b  ->  optCost x ≤ optCost a
          rw [hxa]
          have hle1 : optCost x ≤ optCost c := hh.2.2 c (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) hf
          exact hle1.trans (candBetter_le c a hcond.2)
        · -- b = c: rewrite goal optCost x ≤ optCost b  ->  optCost x ≤ optCost c
          rw [hxc]
          exact hh.2.2 c (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) hf
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert
      · simp only [pick, hcond, ite_false] at h
        have hh := ih (some a) hacc_feas x h
        refine ⟨by
          have hh1 : x ∈ (some a).toList ++ rest := hh.1
          simp only [Option.toList_some, List.mem_append, List.mem_singleton] at hh1
          rw [Option.toList_some, List.mem_append, List.mem_singleton]
          rw [List.mem_cons]
          rcases hh1 with (hxa | hr)
          · exact Or.inl hxa
          · exact Or.inr (Or.inr hr), hh.2.1, ?_⟩
        intro b hb hb_cert
        rw [Option.toList_some, List.mem_append, List.mem_singleton, List.mem_cons] at hb
        rcases hb with (hxa | (hxc | hr))
        · -- b = a: rewrite goal optCost x ≤ optCost b  ->  optCost x ≤ optCost a
          rw [hxa]
          exact hh.2.2 a (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inl rfl) (hacc_feas a rfl)
        · by_cases hc : optCertified c
          · have hnot : ¬ candBetter c a := by
              intro h
              exact hcond ⟨hc, h⟩
            have hle : optCost a ≤ optCost c := candBetter_not_le c a hnot
            have hle_a : optCost x ≤ optCost a := hh.2.2 a (by
              rw [Option.toList_some, List.singleton_append, List.mem_cons]
              exact Or.inl rfl) (hacc_feas a rfl)
            have hle_c : optCost x ≤ optCost c := hle_a.trans hle
            rwa [← hxc] at hle_c
          · rw [hxc] at hb_cert
            exact absurd hb_cert hc
        · exact hh.2.2 b (by
            rw [Option.toList_some, List.singleton_append, List.mem_cons]
            exact Or.inr hr) hb_cert
/-- **Coverage + cert.**  The result of `bestCandidate` is a certified candidate
in the list it was picked from. -/
theorem bestCandidate_feas (cs : List (Nat × Nat)) (x : Nat × Nat)
    (h : bestCandidate cs = some x) : optCertified x ∧ x ∈ cs := by
  have hh := foldBest_spec cs none (by simp) x h
  rw [Option.toList_none, List.nil_append] at hh
  exact ⟨hh.2.1, hh.1⟩

/-- **Minimality.**  The result of `bestCandidate` is at most as cheap as every
certified candidate in the list. -/
theorem bestCandidate_cost_le (cs : List (Nat × Nat)) (x : Nat × Nat)
    (h : bestCandidate cs = some x) (b : Nat × Nat)
    (hb : b ∈ cs) (hb_cert : optCertified b) :
    optCost x ≤ optCost b := by
  have hh := foldBest_spec cs none (by simp) x h
  rw [Option.toList_none, List.nil_append] at hh
  exact hh.2.2 b hb hb_cert

/-- The 16+16 split is certified. -/
theorem exactCertifiedBudget_16_16_certified : optCertified (16, 16) :=
  exactCertifiedBudget_16_16_lt

/-- **Existence.**  With `T ≥ 32`, the bounded family contains a certified
candidate (the 16+16 split). -/
theorem boundedFamily_has_feasible {T : Nat} (hT : 32 ≤ T) :
    ∃ b, b ∈ boundedFamily T ∧ optCertified b :=
  ⟨(16, 16), boundedFamily_mem (by omega), exactCertifiedBudget_16_16_certified⟩

/-- **No-empty-fold.**  The fold with a `some` accumulator never yields `none`. -/
theorem foldBest_some_of_acc (cs : List (Nat × Nat)) (acc : Option (Nat × Nat))
    (h : ∃ a, acc = some a) : ∃ y, foldBest cs acc = some y := by
  classical
  induction cs generalizing acc with
  | nil =>
    cases acc with
    | none =>
      obtain ⟨a, h_eq⟩ := h
      injection h_eq
    | some a =>
      exact ⟨a, rfl⟩
  | cons c rest ih =>
    cases acc with
    | none =>
      obtain ⟨a, h_eq⟩ := h
      injection h_eq
    | some a =>
      simp only [foldBest]
      by_cases hcond : optCertified c ∧ candBetter c a
      · simp only [pick, hcond, and_true, ite_true]
        exact ih (some c) ⟨c, rfl⟩
      · simp only [pick, hcond, ite_false]
        exact ih (some a) ⟨a, rfl⟩

/-- **Exists-some for the empty initial accumulator.**  With a certified
candidate in the list, the fold with `none` initial accumulator yields `some`. -/
theorem foldBest_some_of_certified (cs : List (Nat × Nat))
    (h : ∃ b, b ∈ cs ∧ optCertified b) :
    ∃ y, foldBest cs none = some y := by
  classical
  induction cs with
  | nil => exact absurd h (by simp)
  | cons c rest ih =>
    rcases h with ⟨b, hb_mem, hb_cert⟩
    rw [List.mem_cons] at hb_mem
    by_cases hcert : optCertified c
    · have hh := foldBest_some_of_acc rest (some c) ⟨c, rfl⟩
      obtain ⟨y, hy⟩ := hh
      refine ⟨y, ?_⟩
      simp only [foldBest, pick, hcert, ite_true]
      exact hy
    · rcases hb_mem with hbc | hrest
      · rw [hbc] at hb_cert
        exact absurd hb_cert hcert
      · have hh := ih ⟨b, hrest, hb_cert⟩
        obtain ⟨y, hy⟩ := hh
        refine ⟨y, ?_⟩
        simp only [foldBest, pick, hcert, ite_false]
        exact hy

/-- **Selected candidate.**  The bounded family's fold-selected candidate is
(16, 16): its cost is 35, at most that of every certified candidate in the
family, and feasibility bounds (r, s ≥ 16) force uniqueness. -/
theorem bestCandidate_boundedFamily_eq_16_16 {T : Nat} (hT : 32 ≤ T) :
    bestCandidate (boundedFamily T) = some (16, 16) := by
  classical
  have h := foldBest_some_of_certified (boundedFamily T) (boundedFamily_has_feasible hT)
  obtain ⟨y, hy⟩ := h
  have hf := bestCandidate_feas (boundedFamily T) y hy
  have hr : 16 ≤ y.1 := exactCertifiedBudget_feasible_left hf.1
  have hs : 16 ≤ y.2 := exactCertifiedBudget_feasible_right hf.1
  have h16 : (16, 16) ∈ boundedFamily T := boundedFamily_mem (by omega)
  have h16_cert : optCertified (16, 16) := exactCertifiedBudget_16_16_certified
  have hmin := bestCandidate_cost_le (boundedFamily T) y hy (16, 16) h16 h16_cert
  have h35 : optCost y ≤ 35 := by rwa [optCost] at hmin
  have hge : 35 ≤ optCost y := by
    unfold optCost
    omega
  have hcost : optCost y = 35 := le_antisymm hmin hge
  have hy32 : y.1 + y.2 = 32 := by
    have : 3 + y.1 + y.2 = 35 := hcost
    omega
  have hy16 : y = (16, 16) := by
    have hy16' : y.1 = 16 ∧ y.2 = 16 := by omega
    exact Prod.ext hy16'.1 hy16'.2
  rw [hy16] at hy
  exact hy

/-- The fold-selected candidate of the bounded family is the unique
minimum-cost certified candidate in it. -/
theorem bestCandidate_boundedFamily_optimal {T : Nat} (hT : 32 ≤ T)
    (h : bestCandidate (boundedFamily T) = some x) :
    x = (16, 16) := by
  classical
  have h16 : (16, 16) ∈ boundedFamily T := boundedFamily_mem (by omega)
  have h16_cert : optCertified (16, 16) := exactCertifiedBudget_16_16_certified
  have hr : 16 ≤ x.1 := exactCertifiedBudget_feasible_left (bestCandidate_feas _ _ h).1
  have hs : 16 ≤ x.2 := exactCertifiedBudget_feasible_right (bestCandidate_feas _ _ h).1
  have hmin := bestCandidate_cost_le (boundedFamily T) x h (16, 16) h16 h16_cert
  have hcost : optCost x = 35 := by
    have h35 : optCost x ≤ 35 := by rwa [optCost] at hmin
    have hge : 35 ≤ optCost x := by unfold optCost; omega
    exact le_antisymm hmin hge
  have : x.1 + x.2 = 32 := by
    have : 3 + x.1 + x.2 = 35 := hcost
    omega
  have : x.1 = 16 ∧ x.2 = 16 := by omega
  exact Prod.ext this.1 this.2

/-- The 16+16 split is the unique minimum-cost certified candidate of the
bounded family: its cost is 35 units and at most that of every other certified
candidate in the family. -/
theorem boundedFamily_bestCandidate_optimal {T : Nat} (hT : 32 ≤ T) :
    ∀ b ∈ boundedFamily T, optCertified b → optCost (16, 16) ≤ optCost b := by
  intro b hb hb_cert
  have hsel : bestCandidate (boundedFamily T) = some (16, 16) :=
    bestCandidate_boundedFamily_eq_16_16 hT
  exact bestCandidate_cost_le (boundedFamily T) (16, 16) hsel b hb hb_cert

/-- **Fold-selected candidate: cost + TV for every deterministic start.**  Composing
    the fold's coverage/feasibility fact (`bestCandidate_feas`) with the
    per-candidate execution bounds (`riffleSchedule_direct_execution_tv_le_exactBudget`)
    and the cost equality (`riffleSchedule_direct_execution_cost`), the
    fold-selected candidate of any candidate list carries an explicit operational
    certificate: its costed schedule is certified sound — within
    `exactCertifiedBudget r s` of the uniform deck — for **every** deterministic
    99-card start, not just the identity/segregated start. -/
theorem bestCandidate_schedule_tv_cost (cs : List (Nat × Nat)) (x : Nat × Nat) (d : Deck 99)
    (h : bestCandidate cs = some x)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    CostedKernel.protocolCost (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
      TerminalReset.S c_exchange c_left c_right hc hl hr x.1 x.2) =
      3 * c_exchange + (x.1 * c_left + x.2 * c_right) ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
        TerminalReset.S c_exchange c_left c_right hc hl hr x.1 x.2)))
      (GSR.uniformDist (Deck 99)) ≤ exactCertifiedBudget x.1 x.2 := by
  have hf := bestCandidate_feas cs x h
  exact ⟨riffleSchedule_direct_execution_cost x.1 x.2 c_exchange c_left c_right hc hl hr,
    riffleSchedule_direct_execution_tv_le_exactBudget d x.1 x.2 c_exchange c_left c_right hc hl hr⟩

/-- **The (16, 16) fold selection is operational.**  The bounded family's selected
    candidate (16, 16) has its costed schedule certifiable for every deterministic
    99-card start under the exact-TV budget — its TV is within
    `exactCertifiedBudget 16 16` of the uniform deck, at cost `35` in the equal-cost
    scalar model. -/
theorem boundedFamily_16_16_operational_certificate {T : Nat} (hT : 32 ≤ T) (d : Deck 99)
    (c_exchange c_left c_right : Rat)
    (hc : 0 ≤ c_exchange) (hl : 0 ≤ c_left) (hr : 0 ≤ c_right) :
    CostedKernel.protocolCost (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
      TerminalReset.S c_exchange c_left c_right hc hl hr 16 16) =
      3 * c_exchange + (16 * c_left + 16 * c_right) ∧
    Dist.tv (FiniteKernel.apply (Dist.pointMass d)
      (kernelOfCosted (riffleSchedule 99 50 (by norm_num) (by norm_num) (by norm_num)
        TerminalReset.S c_exchange c_left c_right hc hl hr 16 16)))
      (GSR.uniformDist (Deck 99)) ≤ exactCertifiedBudget 16 16 :=
  bestCandidate_schedule_tv_cost (boundedFamily T) (16, 16) d
    (bestCandidate_boundedFamily_eq_16_16 hT) c_exchange c_left c_right hc hl hr

/-- **The 32-riffle minimum, as a fold-verified bounded-family statement.**
The 16+16 split is certified and is the minimum-cost certified candidate of
the bounded family (its cost is 35 units). -/
theorem boundedFamily_16_16_optimal {T : Nat} (hT : 32 ≤ T) :
    optCertified (16, 16) ∧
      (∀ b ∈ boundedFamily T, optCertified b → optCost (16, 16) ≤ optCost b) ∧
      optCost (16, 16) = 35 := by
  exact ⟨exactCertifiedBudget_16_16_certified, boundedFamily_bestCandidate_optimal hT,
    by norm_num [optCost]⟩

/-! ## The weighted-cost fold (guide §2.1, generic generic lemma)

The fold this section proves generic in a cost function and a feasibility
predicate: the equal-cost fold `foldBest` is the specialization at
`cost = optCost` and `feas = optCertified` (witness: `foldBest_eq_foldBestCost`).
The weighted-optimality comparisons (`weighted_cost_ge_16_16`,
`weighted_cost_strict_of_ne`, collision-family bounds) are now stated for this
generic fold as well. -/

/-- **Weighted-fold soundness.**  If the weighted fold returns a candidate
`x`, then `x` is feasible in the processed list and its weighted cost is at
most that of every feasible candidate in the list. -/
theorem bestCandidateCost_feas_le (cost : Nat × Nat → Nat) (feas : Nat × Nat → Prop)
    [DecidablePred feas] (cs : List (Nat × Nat)) (x : Nat × Nat)
    (h : bestCandidateCost cost feas cs = some x) (b : Nat × Nat)
    (hb : b ∈ cs) (hb_cert : feas b) :
    feas x ∧ cost x ≤ cost b := by
  have hh := foldBestCost_spec cost feas cs none (by simp) x h
  rw [Option.toList_none, List.nil_append] at hh
  exact ⟨hh.2.1, hh.2.2 b hb hb_cert⟩

/-- **Weighted fold selects the (16, 16) witness.**  Over `boundedFamily T`,
the weighted fold returns a feasible candidate `x` with
`weightedCost x = 16*cL + 16*cR` (the (16,16) witness's weighted cost) —
because the exact-cost constraint (r ≥ 16, s ≥ 16) forces it to be no more
than the (16,16) witness.  Proved via the generic fold soundness plus the
weighted minimum comparison. -/
theorem bestCandidateCost_16_16 {T cL cR : Nat} (hT : 32 ≤ T) :
    ∀ x : Nat × Nat, bestCandidateCost (fun (a, b) => a * cL + b * cR)
        optCertified (boundedFamily T) = some x →
      optCertified x ∧ x.1 * cL + x.2 * cR = 16 * cL + 16 * cR := by
  intro x hx
  have hf16 : optCertified (16, 16) := exactCertifiedBudget_16_16_certified
  have hmem : (16, 16) ∈ boundedFamily T := boundedFamily_mem (by omega)
  have hh := bestCandidateCost_feas_le (fun (a, b) => a * cL + b * cR)
    optCertified (boundedFamily T) x hx (16, 16) hmem hf16
  have hf := hh.1
  have hle := hh.2
  -- (16,16) is the weighted minimum (feasibility implies r ≥ 16, s ≥ 16)
  have hr := exactCertifiedBudget_feasible_left hf
  have hs := exactCertifiedBudget_feasible_right hf
  have hge : 16 * cL + 16 * cR ≤ x.1 * cL + x.2 * cR := by
    have hr16 : 16 ≤ x.1 := hr
    have hs16 : 16 ≤ x.2 := hs
    have hmul1 : 16 * cL ≤ x.1 * cL := Nat.mul_le_mul_right _ hr16
    have hmul2 : 16 * cR ≤ x.2 * cR := Nat.mul_le_mul_right _ hs16
    omega
  constructor
  · exact hf
  · exact le_antisymm hle hge

/-! ## The Pareto frontier (guide §2.1)

The bounded family is compared on the **scalar keys** `(optCost,
exactCertifiedBudget)` — never the kernels.  A budget is an **upper bound** on
the actual exact TV of the schedule (via
`riffleSchedule_direct_execution_tv_le_exactBudget`), not an exact TV value of
a mixed protocol; no `1/1000` threshold is imposed here.  A candidate `y`
**dominates** `x` when `y` costs no more and carries no larger budget, with at
least one strict.  The frontier is the set of family candidates not strictly
dominated by another family candidate.

The dominance condition is computed with `List.any` over the family's actual
elements, so the filter is computable without demanding decidability of the
universal statement over an infinite type.  Note: **full** evaluation of
`paretoFrontier T` at production sizes (T = 32/45) is impractical in-Lean —
every candidate comparison costs an exact `productTV` evaluation.  The
frontier theorems below are the **structural** certification (membership and
non-domination); the executable exhaustive frontier remains the Python
evaluator `experiments/optimizer_report.py` at the same budgets. -/

/-- **Strict dominance** on the scalar keys of a candidate in the bounded
family. -/
def paretoDominates (y x : Nat × Nat) : Prop :=
  optCost y ≤ optCost x ∧
  exactCertifiedBudget y.1 y.2 ≤ exactCertifiedBudget x.1 x.2 ∧
  (optCost y < optCost x ∨
    exactCertifiedBudget y.1 y.2 < exactCertifiedBudget x.1 x.2)

instance (y x : Nat × Nat) : Decidable (paretoDominates y x) :=
  inferInstanceAs (Decidable (optCost y ≤ optCost x ∧
    exactCertifiedBudget y.1 y.2 ≤ exactCertifiedBudget x.1 x.2 ∧
      (optCost y < optCost x ∨
        exactCertifiedBudget y.1 y.2 < exactCertifiedBudget x.1 x.2)))

/-- The frontier condition for a candidate `x`: no other family candidate
strictly dominates `x`. -/
def paretoFrontierCond (T : Nat) (x : Nat × Nat) : Bool :=
  decide ((boundedFamily T).any (fun y => decide (paretoDominates y x)) = false)

/-- The **Pareto frontier** of the bounded family: candidates `x` in the family
with no other family candidate strictly dominating `x`. -/
def paretoFrontier (T : Nat) : List (Nat × Nat) :=
  (boundedFamily T).filter (paretoFrontierCond T)

/-- **Frontier membership, forward.**  `x` is on the frontier iff it is in the
family and no other family candidate strictly dominates it. -/
theorem paretoFrontier_mem {T : Nat} {x : Nat × Nat} (h : x ∈ paretoFrontier T) :
    x ∈ boundedFamily T ∧ ¬ ∃ y ∈ boundedFamily T, paretoDominates y x := by
  unfold paretoFrontier at h
  rw [List.mem_filter] at h
  have hcond : paretoFrontierCond T x = true := h.2
  unfold paretoFrontierCond at hcond
  rw [decide_eq_true_iff] at hcond
  refine ⟨h.1, ?_⟩
  intro ⟨y, hy_mem, hy_dom⟩
  have hall : (boundedFamily T).any (fun y => decide (paretoDominates y x)) = true :=
    (List.any_iff_exists_prop.mpr ⟨y, hy_mem, hy_dom⟩)
  rw [hcond] at hall
  exact Bool.false_ne_true hall

/-- **Frontier membership, converse.**  Any family candidate with no dominating
candidate is on the frontier. -/
theorem mem_paretoFrontier {T : Nat} {x : Nat × Nat} (hx : x ∈ boundedFamily T)
    (hnd : ¬ ∃ y ∈ boundedFamily T, paretoDominates y x) :
    x ∈ paretoFrontier T := by
  unfold paretoFrontier
  rw [List.mem_filter]
  refine ⟨hx, ?_⟩
  unfold paretoFrontierCond
  rw [decide_eq_true_iff]
  rw [Bool.eq_false_iff]
  intro hall
  rw [List.any_iff_exists_prop] at hall
  obtain ⟨a, hamem, hadom⟩ := hall
  exact hnd ⟨a, hamem, hadom⟩

/-- **The frontier is a subset of the family** — every frontier candidate is a
family candidate. -/
theorem paretoFrontier_sublist (T : Nat) :
    ∀ x ∈ paretoFrontier T, x ∈ boundedFamily T := by
  intro x hx
  exact (paretoFrontier_mem hx).1

/-- **Frontier iff** — the frontier is exactly the non-dominated part of the
family. -/
theorem paretoFrontier_iff {T : Nat} {x : Nat × Nat} :
    x ∈ paretoFrontier T ↔
      x ∈ boundedFamily T ∧ ¬ ∃ y ∈ boundedFamily T, paretoDominates y x :=
  ⟨paretoFrontier_mem, fun ⟨h1, h2⟩ => mem_paretoFrontier h1 h2⟩

end Optimizer
end FiniteDeck
end Shufflemath