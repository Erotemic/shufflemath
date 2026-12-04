/- Operator consumer: these propositions test the production predicate, not a
   separate test-only predicate. The full general soundness proof is required
   by the semantic acceptance document as well. -/
module
public import Shufflemath
@[expose] public section
namespace Shufflemath.OperatorAcceptance
open FiniteDeck.MixedOptimizer

theorem mixed_reject : ¬ mixedFeasibleProd { seq := [24], r := 16, s := 16 } :=
  mixedProduction_reject_one_exchange

theorem mixed_accept : mixedFeasibleProd { seq := [25,25,25], r := 16, s := 16 } :=
  mixedProduction_accept_three_exchanges

-- Unit costs include exchanges. This is false for the previous terminal-only cost.
theorem mixed_cost : mixedCostProd { seq := [25,25,25], r := 16, s := 16 } = 35 := by decide

#print axioms mixed_reject
#print axioms mixed_accept
#print axioms mixed_cost

end Shufflemath.OperatorAcceptance
