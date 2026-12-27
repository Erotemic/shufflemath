module

public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# Riffle one hand and rotate the resting packet

Let `m` be the active hand and `N - m` the number of cards resting.
Exchange the whole resting packet for the bottom of the hand after each
batch of riffles. Two consecutive uniform hand shuffles absorb uniform
permutations of the resting packets. This identifies the comparison chain
with the existing two-pile urn chain. After the first two batches, the
error of each finite batch only needs the two-slice bound.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

namespace Overlap

variable {N m : ℕ} (hm : m ≤ N) (hk : N - m ≤ m) (hs : ∑ i, caps N m i = N)

local notation "S" => twoPileSwap N m (N - m) hm hk le_rfl
local notation "K" => fixedCutDeck hm hk le_rfl
local notation "J" => idealRound hm hk le_rfl hs
local notation "activeMix" => mix hs 0
local notation "B" => mix hs 1
local notation "L" => embedOneDeck N 2 (caps N m) hs 0
local notation "R" => embedOneDeck N 2 (caps N m) hs 1

/-- A permutation of the rest becomes a permutation inside the hand across an exchange. -/
lemma conjugate (q : Perm (Fin (caps N m 1))) : ∃ p, L p = S * R q * S := by
  apply exists_left hs hm
  intro x hx
  have lt : (S x : ℕ) < m := by
    rw [swap_val]
    split_ifs <;> omega
  have h : R q (S x) = S x := embed_right_left hs q ⟨_, lt⟩ hm
  rw [Perm.mul_apply, Perm.mul_apply, h, twoPileSwap_involutive]

/-- The next uniform hand shuffle hides a reordering of the resting cards. -/
lemma next (g : Deck N → ℝ) (σ : Deck N) :
    B (fun τ => activeMix g (K τ)) σ = activeMix g (K σ) := by
  change (avg fun q => activeMix g (σ * R q * S)) = activeMix g (σ * S)
  refine (congrArg avg (funext fun q => ?_)).trans (avg_same _)
  obtain ⟨p, hp⟩ := conjugate hm hk hs q
  refine Eq.trans (congrArg avg (funext fun a => congrArg g ?_)) (avg_mul_left p fun a => g (σ * S * L a))
  rw [embedOneDeck_mul, hp]
  change σ * R q * S * L a = _
  simp only [mul_assoc, ← mul_assoc S S, swap_mul_self, one_mul]

/-- A uniform hand shuffle hides a reordering of the new resting cards. -/
lemma previous (g : Deck N → ℝ) (σ : Deck N) :
    activeMix (fun τ => B g (K τ)) σ = activeMix (fun τ => g (K τ)) σ := by
  change (avg fun p => avg fun q => g (σ * L p * S * R q)) = avg fun p => g (σ * L p * S)
  rw [show (avg fun p => avg fun q => g (σ * L p * S * R q)) =
      avg fun q => avg fun p => g (σ * L p * S * R q) by
        simp only [avg, ← Finset.sum_div]; rw [Finset.sum_comm, div_right_comm]]
  refine (congrArg avg (funext fun q => ?_)).trans (avg_same _)
  obtain ⟨a, ha⟩ := conjugate hm hk hs q
  refine Eq.trans (congrArg avg (funext fun p => congrArg g ?_)) (avg_mul_right a fun p => g (σ * L p * S))
  rw [embedOneDeck_mul, ha]
  simp only [mul_assoc, swap_mul_self, mul_one]

lemma round_eq (g : Deck N → ℝ) : J g = activeMix (B fun τ => g (K τ)) :=
  funext fun σ => ideal_eq_mix hs _ σ

/-- The ideal two-pile round can omit the next resting shuffle. -/
lemma compress (g : Deck N → ℝ) : J (activeMix g) = J (activeMix (B g)) := by
  rw [round_eq, round_eq, funext (next hm hk hs g), funext (next hm hk hs (B g)),
      mix_comm hs hm g, funext (previous hm hk hs (activeMix g))]

/-- Starting from an arbitrary deck, two active batches suffice to recover
the ideal two-pile law. No shuffling of the resting packet is performed. -/
theorem two (g : Deck N → ℝ) :
    activeMix (fun σ => activeMix (fun τ => g (K τ)) (K σ)) = J (J g) := by
  have e := compress hm hk hs (fun τ => g (K τ))
  rw [← round_eq hm hk hs g] at e
  rw [← e, round_eq, funext (next hm hk hs _)]

local notation "runHand" => plan K (passes hs 0)

lemma plan_within {g : Deck N → ℝ} (hg : Within 1 g) (rs : List ℕ) : Within 1 (runHand g rs) := by
  induction rs with
  | nil => exact hg
  | cons r rs ih => exact (ih.comp K).ex (passes hs 0 r)

/-- Behind a two-pile ideal round the incoming packet and the retained cards
are each uniform in order. Only their junction survives to first order. -/
lemma after_one (lt : m < N) {v : ℚ} (hv : Junction (m - (N - m)) (N - m) v)
    (r : ℕ) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |J (fun x => ex (passes hs 0 r x) g) σ - J (activeMix g) σ| ≤ (slicedTV m v r : ℚ) := by
  have b := left_sliced hs lt hk le_rfl hg σ hv r
  rw [one_mul] at b
  rw [idealRound, idealStep, idealStep, ex_sub]
  simpa only [fixedCutDeck, passError, ex_ideal, mix] using! b

/-- Compare an arbitrary list of later batches with ideal exchanges. -/
theorem tail (lt : m < N) {v : ℚ} (hv : Junction (m - (N - m)) (N - m) v)
    (rs : List ℕ) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |J (runHand g rs) σ - J^[rs.length + 1] g σ| ≤ ((rs.map (slicedTV m v)).sum : ℚ) := by
  induction rs generalizing σ with
  | nil => simp [plan]
  | cons r rs ih =>
    rw [List.length_cons, iterate_succ_apply', List.map_cons, List.sum_cons, Rat.cast_add]
    refine (abs_sub_le _ (J (J (runHand g rs)) σ) _).trans (add_le_add ?_ ?_)
    · rw [plan, round_eq hm hk hs (runHand g rs), ← compress hm hk hs]
      exact after_one hm hk hs lt hv r ((plan_within hm hk hs hg rs).comp K) σ
    · exact abs_ex_sub_le _ fun y => ih (K y)

/-- The first two batches pay the exact one-hand distances. Every remaining
batch costs at most its sliced distance, for every size of the resting packet. -/
theorem near (lt : m < N) {v : ℚ} (hv : Junction (m - (N - m)) (N - m) v)
    (a b : ℕ) (rs : List ℕ) {g : Deck N → ℝ} (hg : Within 1 g) (σ : Deck N) :
    |runHand g (a :: b :: rs) σ - avg g| ≤
      ((rifflePassTV m a + rifflePassTV m b + (rs.map (slicedTV m v)).sum +
        exchangeChainTV N m (N - m) (rs.length + 1)) : ℚ) := by
  have m0 : 0 < m := by omega
  have first := plan_sub_le (P := pileIdealKernel N 2 (caps N m) hs 0) (κ := K) (A := passes hs 0)
    (e := rifflePassTV m) (fun r => passes_near hs 0 m0 r) (plan_within hm hk hs hg rs) [a,b] σ
  have init : (idealStep (pileIdealKernel N 2 (caps N m) hs 0) K)^[2] (runHand g rs) = J (J (runHand g rs)) := by
    simp only [iterate_succ_apply', iterate_zero_apply]
    funext τ; simp only [idealStep, ex_ideal]
    exact congrFun (two hm hk hs (runHand g rs)) τ
  rw [show [a,b].length = 2 from rfl, init, List.map_cons, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_cons, List.sum_nil, add_zero] at first
  have last := ideal_near lt m0 (show 0 < N - m by omega) hk le_rfl (rs.length + 1) g 1 hg σ
  rw [one_mul, far] at last
  rw [Rat.cast_add, Rat.cast_add]
  refine (abs_sub_le _ (J^[rs.length + 1 + 1] g σ) _).trans (add_le_add ?_ last)
  rw [iterate_succ_apply']
  exact (abs_sub_le _ (J (J (runHand g rs)) σ) _).trans
    (add_le_add first (abs_ex_sub_le _ fun y => tail hm hk hs lt hv rs hg (K y)))

end Overlap

variable {ι : Type*} [DecidableEq ι] {N m : ℕ} {x y z : ι} {f : (ι → List ℕ) → ℝ}

/-- The active pile stays at `x`. Alternate the two resting slots. -/
def rotateRounds (m k : ℕ) : ℕ → List ℕ → ι → ι → ι → Script ι
  | r, [], x, y, _ => List.replicate r (.riffle x) ++ [.stack x y]
  | r, r' :: rs, x, y, z => List.replicate r (.riffle x) ++
      (.cut x z (m - k) :: .stack x y :: rotateRounds m k r' rs x z y)

lemma rotate_packet (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hm : m ≤ N) (hk : N - m ≤ m)
    (σ : Deck N) :
    doStack x y (doCut x z (m - (N - m)) (halves hm x y σ)) =
      halves hm x z (fixedCutDeck hm hk le_rfl σ) := by
  rw [halves, halves, left_of_cut, right_of_cut]
  funext w
  simp only [doStack, doCut, onePile, update_apply]
  by_cases wx : w = x
  · subst wx; simp [hxy, hxz, hxy.symm, hyz]
  by_cases wy : w = y
  · subst wy; simp [wx, hyz]
  by_cases wz : w = z
  · subst wz; simp [wx, wy, hxy]
  · simp [wx, wy, wz]

lemma rotateRounds_eq (hm : m ≤ N) (hk : N - m ≤ m) (hs : ∑ i, caps N m i = N) (r : ℕ)
    (rs : List ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (σ : Deck N) :
    (rotateRounds m (N - m) r rs x y z).expect f (halves hm x y σ) =
      plan (fixedCutDeck hm hk le_rfl) (passes hs 0)
        (fun τ => f (onePile x (deck (fixedCutDeck hm hk le_rfl τ)))) (r :: rs) σ := by
  induction rs generalizing r y z σ with
  | nil =>
    rw [rotateRounds, Script.expect_append, left_eq hxy hm hs, plan]
    congr 1; funext τ
    rw [plan, fixedCutDeck_involutive]
    exact congrArg f (do_join hxy hm τ)
  | cons r' rs ih =>
    rw [rotateRounds, Script.expect_append, left_eq hxy hm hs, plan]
    congr 1; funext τ
    change (rotateRounds m (N - m) r' rs x z y).expect f
      (doStack x y (doCut x z (m - (N - m)) (halves hm x y τ))) = _
    rw [rotate_packet hxy hxz hyz hm hk]
    exact ih r' hxz hxy hyz.symm _

/-- Cut off the rest, rotate it after every batch except the last, and stack. -/
def overlapPiles (N m a b : ℕ) (rs : List ℕ) : Script (Fin 3) :=
  .cut 0 2 m :: rotateRounds m (N - m) a (b :: rs) 0 2 1

theorem overlap_tv_le {cap a b : ℕ} {rs : List ℕ} (hm : m < N) (hk : N - m ≤ m)
    {v : ℚ} (hv : Junction (m - (N - m)) (N - m) v) (h : (overlapPiles N m a b rs).Plays cap N 0 0) :
    (overlapPiles N m a b rs).tv N 0 0 ≤
      ((rifflePassTV m a + rifflePassTV m b + (rs.map (slicedTV m v)).sum +
        exchangeChainTV N m (N - m) (rs.length + 1)) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have hs := twoPilePartition_sum N m hm.le
  have near := Overlap.near hm.le hk hs hm hv a b rs
    ((within_event E).comp (fixedCutDeck hm.le hk le_rfl)) 1
  rw [avg_cut hm.le hk le_rfl fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event] at near
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm.le, rotateRounds_eq hm.le hk hs a (b :: rs)
    (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  linarith [(abs_le.mp near).1]

end Shufflemath.HumanTime
