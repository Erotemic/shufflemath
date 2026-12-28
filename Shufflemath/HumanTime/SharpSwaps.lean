module

public import Shufflemath.HumanTime.JointRiffles
public import Shufflemath.HumanTime.ReversedEnds
public import Shufflemath.HumanTime.TwoSwaps
public import Shufflemath.HumanTime.UpperBound

@[expose] public section

/-!
# Two swaps with unequal middle batches

Allow any certified first-phase moments, using reversal by default.
Use the exact product distance in the middle.
The last phase still uses the operator bounds for piles of up to 50.
-/

namespace Shufflemath.HumanTime

open Finset Equiv FiniteDeck

variable {N m k a c cap : ℕ} {b : ℕ × ℕ} {l ε : ℚ}

/-- A rational certificate, with no square root or rounding. -/
def SharpSwaps (N m k a : ℕ) (b : ℕ × ℕ) (c : ℕ) (l ε : ℚ)
    (A : ℚ := aheadBound m (m-k) a) (B : ℚ := aheadBound (N-m) k a) : Prop :=
  let X := A * B * focus N m k
  let y := ε - jointTV m (N-m) b.1 b.2
  Swap N m k l ∧ m ≤ 50 ∧ N-m ≤ 50 ∧ c ∈ Icc 6 12 ∧
    1 < X ∧ 0 ≤ y ∧ (X-1) * (l + normFifty c / 10^10) ≤ (2*y)^2

theorem SharpSwaps.with_front {A B : ℚ} (h : SharpSwaps N m k a b c l ε A B)
    (x : (avg fun p => folded (slices m (m-k)) (dens m a) p ^ 2) ≤ (A : ℝ))
    (y : (avg fun p => folded (slices (N-m) k) (dens (N-m) a) p ^ 2) ≤ (B : ℝ))
    (hp : (twoPiles m k (a,a) [b, (c,c)]).Plays cap N 0 0) :
    (twoPiles m k (a,a) [b, (c,c)]).tv N 0 0 ≤ (ε : ℝ) := by
  obtain ⟨route,left,right,hc,bound,y0,hy⟩ := h
  have m3 := route.1
  have n3 := route.2.1
  have hk0 := route.2.2.1
  have hk1 := route.2.2.2.1
  have hm : m < N := by omega
  have E := swap_ends route left right hc x y bound hm.le hk0 hk1
  refine two_swaps_of_plan hm hk0 hk1 ?_ hp
  intro g hg σ
  have near := three_phases_of_middle E hm (b := b)
    (joint_phase_near hm (by omega) _ b)
    (y := ((ε - jointTV m (N-m) b.1 b.2 : ℚ) : ℝ))
    (by exact_mod_cast y0) (by exact_mod_cast hy)
    (hg.comp (fixedCutDeck hm.le hk0 hk1)) σ
  rw [avg_cut hm.le hk0 hk1 g,Rat.cast_sub,add_sub_cancel] at near
  exact near

theorem SharpSwaps.near (h : SharpSwaps N m k a b c l ε)
    (hp : (twoPiles m k (a,a) [b, (c,c)]).Plays cap N 0 0) :
    (twoPiles m k (a,a) [b, (c,c)]).tv N 0 0 ≤ (ε : ℝ) := by
  have m3 := h.1.1
  have n3 := h.1.2.1
  exact h.with_front (ahead_sq_rev (by omega : 2 ≤ m) (Nat.sub_le m k) a)
    (ahead_sq_rev (by omega : 2 ≤ N-m) h.1.2.2.2.1 a) hp

/-- The second middle pile takes one fewer pass. -/
def staggered (r c : ℕ) := twoPiles 50 25 (7,7) [(r+1,r),(c,c)]

private lemma staggered_reaches {r : ℕ} (h : SharpSwaps N 50 25 7 (r+1,r) c l ε)
    (legal : (staggered r c).Legal 50 (newView N 0) ∧
      (∀ i ≠ 0, (staggered r c).view (newView N 0) i = []) ∧
      (staggered r c).total Action.tally (newView N 0) = (15 + 2*r + 2*c,5,5,2)) :
    (staggered r c).Reaches 50 N ε (15 + 2*r + 2*c,5,5,2) :=
  ⟨⟨legal.1,legal.2.1⟩, h.near ⟨legal.1,legal.2.1⟩,legal.2.2⟩

theorem staggered_tenth (h : N = 99 ∨ N = 100) :
    (staggered 10 7).Reaches 50 N (1/10) (49,5,5,2) := by
  rcases h with rfl | rfl <;>
    refine staggered_reaches (l := 471/10^6) ?_ (by decide +kernel) <;>
    simp only [SharpSwaps,aheadBound,meanSq,oddBound,oddDiff,secondOrder,jointTV,jointDiff,
      labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

theorem staggered_third (h : N = 99 ∨ N = 100) :
    (staggered 8 6).Reaches 50 N (1/3) (43,5,5,2) := by
  rcases h with rfl | rfl <;>
    refine staggered_reaches (l := 471/10^6) ?_ (by decide +kernel) <;>
    simp only [SharpSwaps,aheadBound,meanSq,oddBound,oddDiff,secondOrder,jointTV,jointDiff,
      labelFiberNum,Nat.choose_eq_descFactorial_div_factorial] <;>
    decide +kernel

end Shufflemath.HumanTime
