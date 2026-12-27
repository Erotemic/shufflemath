module

public import Shufflemath.HumanTime.Answer
public import Shufflemath.HumanTime.Overlap
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-! # Certificates for a full hand and a smaller resting packet -/

namespace Shufflemath.HumanTime

open FiniteDeck

/-- Check two initial batches of length `a` followed by `t` batches of length `c`.
The general bound `overlap_tv_le` also allows unequal batch lengths. -/
theorem overlap_work {cap N m a c t W : ℕ} {v z ε U : ℚ} {P : Profile} {steps : Steps}
    (sizes : 0 < N - m ∧ N - m < m)
    (junction : Junction (m - (N - m)) (N - m) v)
    (ideal : 0 ≤ z ∧ ChainBelow N m (N - m) W (t + 1) z.num.toNat z.den)
    (budget : rifflePassTV m a + rifflePassTV m a + t * slicedTV m v c + z ≤ ε)
    (legal : (overlapPiles N m a a (List.replicate t c)).Legal cap (newView N 0))
    (one : ∀ i ≠ 0, (overlapPiles N m a a (List.replicate t c)).view (newView N 0) i = [])
    (said : (overlapPiles N m a a (List.replicate t c)).say [0] = steps.expand)
    (ends : (overlapPiles N m a a (List.replicate t c)).seats [0] = [0])
    (ok : steps.Ok cap [N] [N]) (cost : steps.cost P [N] = U) : steps.Works cap N ε P U := by
  have h : (overlapPiles N m a a (List.replicate t c)).Plays cap N 0 0 := ⟨legal, one⟩
  refine h.works (ε := ε) ((overlap_tv_le (by omega) (by omega) junction h).trans
    (Rat.cast_le.mpr ?_)) (by omega) le_rfl said ends ok cost
  rw [List.length_replicate, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  exact le_trans (add_le_add le_rfl (chain_below (by omega : m ≤ N) (by omega) ideal.1 ideal.2)) budget

end Shufflemath.HumanTime
