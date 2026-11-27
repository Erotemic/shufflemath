module

public import Shufflemath.Cost
public import Shufflemath.ProtocolCertificate
public import Shufflemath.FiniteDeck.Gate6FiniteGSR
public import Mathlib.Tactic

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
## The cost-optimization certificate for the three-exchange binary-riffle protocol

Pure `Rat` arithmetic, no deck terms.  This lands the scalar content of the
operational 22+21 binary-riffle terminal schedule — the schedule behind
`TerminalReset.terminal_22_21_anyDeck` (three literal exchanges and one final
corrected finite kernel with `2^22` labels on the 50-card left pile and `2^21`
labels on the 49-card right pile).

The three exported facts are:

1. the **sufficient budget** — `terminalBudget r s`, the exact ideal three-round
   TV constant `q3` plus the per-round collision budget for `r` left riffles and
   `s` right riffles.  The shape is `1225 / 2^r + 1176 / 2^s` where
   `1225 = C(50,2)` and `1176 = C(49,2)`;
2. the **feasibility and exact scalar optimality under that bound** —
   `terminalBudget 22 21 < 1/1000`, and no schedule with fewer than 43 binary
   riffles can pass the sufficient bound (`terminalBudget r s < 1/1000 → 43 ≤ r + s`);
3. the **cost export** — the explicit costed list for the schedule, whose
   `protocolCost` is `3 * c_exchange + (r + s) * c_riffle` (`3 * c_exchange +
   43 * c_riffle` at 22+21), together with its nonnegativity.

The scalar lower bound is a bound on the *sufficient-bound* certificate — a
certificate optimality, not a proof that 43 binary riffles is the physical
minimum (that is documented as an open follow-up; see the 2026-11-27
finish-line handoff, section C1).
-/

/-- The left-pile collision budget (50-card pile at `2^r` labels): `C(50,2) / 2^r`. -/
def leftCollisionBudget (r : Nat) : Rat := 1225 / 2 ^ r

/-- The right-pile collision budget (49-card pile at `2^s` labels): `C(49,2) / 2^s`. -/
def rightCollisionBudget (s : Nat) : Rat := 1176 / 2 ^ s

/-- The per-round sufficient collision budget for a terminal-only schedule
    with `r` binary riffles on the left pile and `s` binary riffles on the
    right pile: the row bound of `rowTV_22_21` at `(r, s)`. -/
def collisionBudget (r s : Nat) : Rat := leftCollisionBudget r + rightCollisionBudget s

/-- The terminal-only sufficient budget: the exact ideal three-round TV constant
    `q3` plus the terminal-kernel collision budget. -/
def terminalBudget (r s : Nat) : Rat := q3 + collisionBudget r s

/-- `q3 ≥ 0`: the ideal three-round constant is a ratio of two positive numerals. -/
theorem q3_nonneg : 0 ≤ q3 := by norm_num [q3]

theorem leftCollisionBudget_nonneg (r : Nat) : 0 ≤ leftCollisionBudget r := by
  simp [leftCollisionBudget]
  exact div_nonneg (by norm_num) (by positivity)

theorem rightCollisionBudget_nonneg (s : Nat) : 0 ≤ rightCollisionBudget s := by
  simp [rightCollisionBudget]
  exact div_nonneg (by norm_num) (by positivity)

theorem collisionBudget_nonneg (r s : Nat) : 0 ≤ collisionBudget r s :=
  add_nonneg (leftCollisionBudget_nonneg r) (rightCollisionBudget_nonneg s)

theorem terminalBudget_nonneg (r s : Nat) : 0 ≤ terminalBudget r s :=
  add_nonneg q3_nonneg (collisionBudget_nonneg r s)

/-- The three decisive numeric inequalities (each pure rational arithmetic). -/
theorem leftCollisionBudget_20_gt : (1 / 1000 : Rat) < 1225 / 2 ^ 20 := by norm_num
theorem rightCollisionBudget_20_gt : (1 / 1000 : Rat) < 1176 / 2 ^ 20 := by norm_num
theorem riffles21_gt : (1 / 1000 : Rat) < 2401 / 2 ^ 21 := by norm_num

/-- **Feasibility at 22+21.**  The 22+21 binary-riffle terminal budget is
    strictly below `1/1000` — the concrete scalar content of
    `terminal_22_21_anyDeck`'s budget `q3 + 1225/2^22 + 1176/2^21 < 1/1000`. -/
theorem terminalBudget_22_21_feasible : terminalBudget 22 21 < 1 / 1000 := by
  norm_num [terminalBudget, collisionBudget, leftCollisionBudget, rightCollisionBudget, q3]

/-- **Exact scalar optimality under the sufficient bound.**  Any `(r, s)` of
    left/right binary riffles whose terminal-only sufficient budget is strictly
    below `1/1000` needs at least 43 total binary riffles (`r + s ≥ 43`).

    Proof: the budget is ≥ `q3 + 1225/2^r` and ≥ `q3 + 1176/2^s`, so each left
    and right count must clear 20 — else `q3 + C(50,2)/2^k > 1/1000` already.
    With `r, s ≥ 21` and `r + s ≤ 42`, both equal 21, where the collision
    budget is `(1225 + 1176)/2^21 = 2401/2^21 > 1/1000`, again impossible. -/
theorem terminalBudget_feasible_ge_43 {r s : Nat}
    (h : terminalBudget r s < 1 / 1000) : 43 ≤ r + s := by
  have hq3 : (0 : Rat) ≤ q3 := q3_nonneg
  -- r ≥ 21
  have hr : 21 ≤ r := by
    by_contra hlt
    have hle : r ≤ 20 := by omega
    have hpow : (2 : Rat) ^ r ≤ (2 : Rat) ^ 20 := pow_le_pow_right₀ (by norm_num) hle
    have h1 : (1 : Rat) / (2 : Rat) ^ 20 ≤ (1 : Rat) / (2 : Rat) ^ r :=
      one_div_le_one_div_of_le (by positivity) hpow
    have h2 : (1225 : Rat) / (2 : Rat) ^ 20 ≤ (1225 : Rat) / (2 : Rat) ^ r := by
      have e1 : (1225 : Rat) / (2 : Rat) ^ 20 = 1225 * ((1 : Rat) / (2 : Rat) ^ 20) := by ring
      have e2 : (1225 : Rat) / (2 : Rat) ^ r = 1225 * ((1 : Rat) / (2 : Rat) ^ r) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : Rat) ≤ 1225)
    have hright : (0 : Rat) ≤ 1176 / 2 ^ s := rightCollisionBudget_nonneg s
    have hterm : (1225 : Rat) / 2 ^ 20 ≤ terminalBudget r s := by
      simp only [terminalBudget, collisionBudget, leftCollisionBudget, rightCollisionBudget]
      linarith
    have hcontra : (1225 : Rat) / 2 ^ 20 < 1 / 1000 := lt_of_le_of_lt hterm h
    linarith [hcontra, leftCollisionBudget_20_gt]
  -- s ≥ 21
  have hs : 21 ≤ s := by
    by_contra hlt
    have hle : s ≤ 20 := by omega
    have hpow : (2 : Rat) ^ s ≤ (2 : Rat) ^ 20 := pow_le_pow_right₀ (by norm_num) hle
    have h1 : (1 : Rat) / (2 : Rat) ^ 20 ≤ (1 : Rat) / (2 : Rat) ^ s :=
      one_div_le_one_div_of_le (by positivity) hpow
    have h2 : (1176 : Rat) / (2 : Rat) ^ 20 ≤ (1176 : Rat) / (2 : Rat) ^ s := by
      have e1 : (1176 : Rat) / (2 : Rat) ^ 20 = 1176 * ((1 : Rat) / (2 : Rat) ^ 20) := by ring
      have e2 : (1176 : Rat) / (2 : Rat) ^ s = 1176 * ((1 : Rat) / (2 : Rat) ^ s) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : Rat) ≤ 1176)
    have hleft : (0 : Rat) ≤ 1225 / 2 ^ r := leftCollisionBudget_nonneg r
    have hterm : (1176 : Rat) / 2 ^ 20 ≤ terminalBudget r s := by
      simp only [terminalBudget, collisionBudget, leftCollisionBudget, rightCollisionBudget]
      linarith
    have hcontra : (1176 : Rat) / 2 ^ 20 < 1 / 1000 := lt_of_le_of_lt hterm h
    linarith [hcontra, rightCollisionBudget_20_gt]
  -- r + s = 42 would force r = s = 21, which cannot pass the bound
  by_contra hbad
  have hpair : r = 21 ∧ s = 21 := by omega
  rcases hpair with ⟨hrq, hsq⟩
  subst hrq; subst hsq
  have hterm : (2401 : Rat) / 2 ^ 21 ≤ terminalBudget 21 21 := by
    have h6 : (1225 : Rat) / 2 ^ 21 + 1176 / 2 ^ 21 = 2401 / 2 ^ 21 := by
      rw [← add_div]
      norm_num
    simp only [terminalBudget, collisionBudget, leftCollisionBudget, rightCollisionBudget]
    linarith [h6, hq3]
  have hcontra : (2401 : Rat) / 2 ^ 21 < 1 / 1000 := lt_of_le_of_lt hterm h
  linarith [hcontra, riffles21_gt]

/-! ## The cost export

The scalar cost content of the three-exchange terminal binary schedule, stated
kernel-independently (the `protocolCost` depends only on the per-step costs).
The concrete instantiation is the 22+21 schedule of `terminal_22_21_anyDeck`;
the operational kernel is `FiniteDeck.permutationActionKernel (rhoRoundFiniteCorrectedU …)`.
-/

/-- The abstract terminal-binary schedule: three costed exchange steps then
    `r + s` costed binary-riffle steps, as an explicit list of `CostedKernel`s. -/
def terminalBinaryProtocol {α : Type*} (K : FiniteKernel α α)
    (c_exchange c_riffle : Rat) (hc : 0 ≤ c_exchange) (hr : 0 ≤ c_riffle) (r s : Nat) :
    List (CostedKernel α) :=
  List.replicate 3 ⟨K, c_exchange, hc⟩ ++ List.replicate (r + s) ⟨K, c_riffle, hr⟩

/-- **Cost export.**  The total protocol cost of the three-exchange terminal
    binary schedule is `3 * c_exchange + (r + s) * c_riffle`. -/
theorem terminalBinaryProtocol_cost {α : Type*} (K : FiniteKernel α α)
    (c_exchange c_riffle : Rat) (hc : 0 ≤ c_exchange) (hr : 0 ≤ c_riffle) (r s : Nat) :
    CostedKernel.protocolCost (terminalBinaryProtocol K c_exchange c_riffle hc hr r s) =
      3 * c_exchange + (r + s) * c_riffle := by
  simp only [terminalBinaryProtocol, CostedKernel.protocolCost, List.map_append, List.sum_append,
    List.map_replicate, List.sum_replicate]
  ring

/-- **Cost nonnegativity.**  The total protocol cost of the schedule is nonnegative. -/
theorem terminalBinaryProtocol_nonneg {α : Type*} (K : FiniteKernel α α)
    (c_exchange c_riffle : Rat) (hc : 0 ≤ c_exchange) (hr : 0 ≤ c_riffle) (r s : Nat) :
    0 ≤ CostedKernel.protocolCost (terminalBinaryProtocol K c_exchange c_riffle hc hr r s) :=
  CostedKernel.protocolCost_nonneg _

/-- **The concrete 22+21 certificate cost.**  At 22 left + 21 right binary
    riffles (43 total) the schedule costs `3 * c_exchange + 43 * c_riffle`. -/
theorem terminalBinaryProtocol_22_21_cost {α : Type*} (K : FiniteKernel α α)
    (c_exchange c_riffle : Rat) (hc : 0 ≤ c_exchange) (hr : 0 ≤ c_riffle) :
    CostedKernel.protocolCost (terminalBinaryProtocol K c_exchange c_riffle hc hr 22 21) =
      3 * c_exchange + 43 * c_riffle := by
  rw [terminalBinaryProtocol_cost]
  norm_num

end FiniteDeck
end Shufflemath
