module

public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# A resting pile

If every exchange moves the whole second pile, that pile need not be riffled: a uniform
first pile absorbs its order on either side of the exchange (`right_absorbed`,
`absorbed_right`).  So `resting` is as good as `twoPiles` with an ideal second pile, and
its route is one cut and one stack.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

variable {ι : Type*} [DecidableEq ι] {N m : ℕ} {a b c : ι}

/-! ### Uniform piles absorb -/

variable (hs : ∑ i, caps N m i = N)

variable (hm : m ≤ N) (hk : N - m ≤ m)

/-- Exchanging the whole second pile turns its reorderings into reorderings of the first. -/
lemma exists_conj (q) : ∃ q', twoPileSwap N m (N - m) hm hk le_rfl *
      embedOneDeck N 2 (caps N m) hs 1 q * twoPileSwap N m (N - m) hm hk le_rfl =
    embedOneDeck N 2 (caps N m) hs 0 q' := by
  refine (exists_left hs hm _ fun x hx => ?_).imp fun _ => Eq.symm
  have down : twoPileSwap N m (N - m) hm hk le_rfl x = ⟨x - (N - m), by omega⟩ :=
    tpSwapCore_of_blockB N m (N - m) hm hk le_rfl ⟨hx, by omega⟩
  have fix : embedOneDeck N 2 (caps N m) hs 1 q ⟨x - (N - m), by omega⟩ = ⟨x - (N - m), by omega⟩ :=
    embed_right_left hs q ⟨x - (N - m), by omega⟩ hm
  rw [Perm.mul_apply, Perm.mul_apply, down, fix, ← down]
  exact twoPileSwap_involutive N m (N - m) hm hk le_rfl x

/-- Exchange, seen by a statistic. -/
noncomputable def swapped (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  G (fixedCutDeck hm hk le_rfl σ)

lemma swap_sq : twoPileSwap N m (N - m) hm hk le_rfl * twoPileSwap N m (N - m) hm hk le_rfl = 1 :=
  Equiv.ext (twoPileSwap_involutive _ _ _ _ _ _)

lemma right_absorbed (G : Deck N → ℝ) :
    mix hs 0 (swapped hm hk (mix hs 1 G)) = mix hs 0 (swapped hm hk G) := by
  funext σ
  have swap : ∀ F : Perm (Fin (caps N m 0)) → Perm (Fin (caps N m 1)) → ℝ,
      avg (fun q => avg (F q)) = avg fun p => avg fun q => F q p := fun F => by
    simp only [avg, ← Finset.sum_div]; rw [Finset.sum_comm, div_right_comm]
  simp only [mix, swapped]
  rw [swap]
  refine (congrArg avg (funext fun p => ?_)).trans (avg_same _)
  obtain ⟨p', hp⟩ := exists_conj hs hm hk p
  refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_right p' _)
  refine congrArg G ?_
  rw [embedOneDeck_mul, ← hp]
  change σ * _ * _ * _ = σ * (_ * (_ * _ * _)) * _
  simp only [mul_assoc, swap_sq, mul_one]

lemma absorbed_right (G : Deck N → ℝ) :
    mix hs 1 (swapped hm hk (mix hs 0 G)) = swapped hm hk (mix hs 0 G) := by
  funext σ
  simp only [mix, swapped]
  refine (congrArg avg (funext fun p => ?_)).trans (avg_same _)
  obtain ⟨p', hp⟩ := exists_conj hs hm hk p
  refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_left p' _)
  refine congrArg G ?_
  rw [embedOneDeck_mul, ← hp]
  change σ * _ * _ * _ = σ * _ * (_ * _ * _ * _)
  have e : ∀ x y : Perm (Fin N), twoPileSwap N m (N - m) hm hk le_rfl *
      (twoPileSwap N m (N - m) hm hk le_rfl * x) = x := fun x _ => by
    rw [← mul_assoc, swap_sq, one_mul]
  simp only [mul_assoc, e _ 1]

/-- Riffling the second pile changes nothing once there is an exchange. -/
lemma resting_ideal (R : ℕ) (G : Deck N → ℝ) :
    (fun G => mix hs 0 (swapped hm hk G))^[R + 1] (mix hs 0 G) =
      (idealRound hm hk le_rfl hs)^[R + 1] fun σ => ex (pileIdealProtocol N 2 (caps N m) hs σ) G := by
  have round : idealRound hm hk le_rfl hs = fun G => mix hs 0 (mix hs 1 (swapped hm hk G)) :=
    funext fun G => funext fun σ => ideal_eq_mix hs _ σ
  have last : (fun σ => ex (pileIdealProtocol N 2 (caps N m) hs σ) G) = mix hs 0 (mix hs 1 G) :=
    funext fun σ => ideal_eq_mix hs G σ
  rw [round, last]
  induction R with
  | zero =>
    simp only [zero_add, iterate_one]
    rw [absorbed_right, mix_comm hs hm, right_absorbed]
  | succ R ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply' _ (R + 1), iterate_succ_apply']
    rw [absorbed_right]

/-! ### The script -/

/-- Riffle the first pile; swap its bottom cards with the resting pile; repeat. -/
def restingRounds (t : ℕ) : ℕ → List ℕ → ι → ι → ι → Script ι
  | r, [], a, b, _ => List.replicate r (.riffle a) ++ [.stack a b]
  | r, r' :: rs, a, b, c =>
    List.replicate r (.riffle a) ++ (.cut a c t :: .stack a b :: restingRounds t r' rs a c b)

lemma do_rest (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : Deck N) :
    doStack a b (doCut a c (m - (N - m)) (halves hm a b σ)) =
      halves hm a c (fixedCutDeck hm hk le_rfl σ) := by
  rw [halves, halves, left_of_cut, right_of_cut]
  funext x
  simp only [doStack, doCut, onePile, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab, hac, hab.symm, hbc]
  by_cases xb : x = b
  · subst xb; simp [xa, hbc]
  by_cases xc : x = c
  · subst xc; simp [xa, xb, hab]
  · simp [xa, xb, xc]

/-- The script is a plan in the sense of `plan_near`. -/
theorem resting_eq {f : (ι → List ℕ) → ℝ} (r : ℕ) (rs : List ℕ) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (σ : Deck N) :
    (restingRounds (m - (N - m)) r rs a b c).expect f (halves hm a b σ) =
      plan (fixedCutDeck hm hk le_rfl) (passes hs 0)
        (fun τ => f (onePile a (deck (fixedCutDeck hm hk le_rfl τ)))) (r :: rs) σ := by
  induction rs generalizing r b c σ with
  | nil =>
    rw [restingRounds, Script.expect_append, left_eq hab hm hs, plan]
    congr 1; funext τ
    rw [plan, fixedCutDeck_involutive]
    exact congrArg f (do_join hab hm τ)
  | cons r' rs ih =>
    rw [restingRounds, Script.expect_append, left_eq hab hm hs, plan]
    congr 1; funext τ
    refine Eq.trans ?_ (ih r' hac hab hbc.symm _)
    exact congrArg (Script.expect (restingRounds (m - (N - m)) r' rs a c b) f)
      (do_rest hm hk hab hac hbc τ)

lemma resting_near (hm : m < N) (h0m : 0 < m) (n : ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |(idealStep (pileIdealKernel N 2 (caps N m) (twoPilePartition_sum N m hm.le) 0)
      (fixedCutDeck hm.le hk le_rfl))^[n + 1] G σ - avg G| ≤ w * (far N m (N - m) n : ℚ) := by
  cases n with
  | zero => simpa [far] using one_step_near hG σ
  | succ n =>
    have step : idealStep (pileIdealKernel N 2 (caps N m) (twoPilePartition_sum N m hm.le) 0)
        (fixedCutDeck hm.le hk le_rfl) =
        fun G => mix (twoPilePartition_sum N m hm.le) 0 (swapped hm.le hk G) :=
      funext fun G => funext fun σ => ex_ideal _ 0 σ _
    have same := congrFun (resting_ideal (twoPilePartition_sum N m hm.le) hm.le hk n
      (swapped hm.le hk G)) σ
    rw [step, iterate_succ_apply, same]
    have := ideal_near hm h0m (by omega) hk le_rfl (n + 1) G w hG σ
    rwa [iterate_succ_apply] at this

/-- Behind an ideal round the first pile holds one slice of uniform order and the two cards of
the resting pile. -/
lemma resting_sliced (hm : m < N) (h2 : N - m = 2) (h3 : 2 < m) {v : ℚ} (hv : 0 < v)
    (var : (2 / 3 * (1 + 1 / (m - 2 : ℕ)) : ℚ) ≤ v ^ 2) (r : ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |idealStep (pileIdealKernel N 2 (caps N m) hs 0) (fixedCutDeck hm.le hk le_rfl)
      (fun y => ex (passes hs 0 r y) G - ex (pileIdealKernel N 2 (caps N m) hs 0 y) G) σ| ≤
      w * (slicedTV m v r : ℚ) := by
  let := Fintype.ofFinite (topSlice (caps N m 0) (m - (N - m)))
  refine hidden_error (d := passError hs 0 r G)
    (fun x : topSlice (caps N m 0) (m - (N - m)) => embedOneDeck N 2 (caps N m) hs 0 x)
    (swap_mul_self _ _ _) (fun x F => ?_)
    (passError_sliced hs 0 (show 0 < m by omega) _ hv ?_ r hG)
  · obtain ⟨q, hq⟩ := exists_left hs hm.le (twoPileSwap N m (N - m) hm.le hk le_rfl *
      embedOneDeck N 2 (caps N m) hs 0 x * twoPileSwap N m (N - m) hm.le hk le_rfl) fun y hy => by
      have := y.isLt
      have a := swap_val hm.le hk le_rfl y
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)] at a
      have lt : (twoPileSwap N m (N - m) hm.le hk le_rfl y : ℕ) < m := by omega
      have b : embedOneDeck N 2 (caps N m) hs 0 x (twoPileSwap N m (N - m) hm.le hk le_rfl y) =
          twoPileSwap N m (N - m) hm.le hk le_rfl y := by
        refine (embed_left hs x ⟨_, lt⟩ hm.le).trans ?_
        rw [x.2 ⟨_, lt⟩ (show m - (N - m) ≤ (twoPileSwap N m (N - m) hm.le hk le_rfl y : ℕ) by omega)]
        rfl
      rw [Perm.mul_apply, Perm.mul_apply, b, twoPileSwap_involutive]
    rw [← hq, ex_ideal, ex_ideal]
    refine Eq.trans (congrArg avg (funext fun p => congrArg F ?_)) (avg_mul_right q
      fun p => F ((embedOneDeck N 2 (caps N m) hs 0 p).trans σ))
    rw [embedOneDeck_mul]; rfl
  · refine (topSlice_var (s := caps N m 0) (by omega)
      (show m = m - (N - m) + 2 by omega)).trans_le ?_
    have := (Rat.cast_le (K := ℝ)).mpr var
    push_cast at this
    rw [h2]; exact this

/-- Three slots: the riffled pile, room for the next resting pile, and the resting pile. -/
def resting (N m r : ℕ) (rs : List ℕ) : Script (Fin 3) :=
  .cut 0 2 m :: restingRounds (m - (N - m)) r rs 0 2 1

theorem resting_tv_le {cap r : ℕ} {rs : List ℕ} (l l' : List ℕ) (split : r :: rs = l ++ l')
    (hm : m < N) (hk : N - m ≤ m) (h2 : N - m = 2) (h3 : 2 < m) {v : ℚ}
    (hv : 0 < v) (var : (2 / 3 * (1 + 1 / (m - 2 : ℕ)) : ℚ) ≤ v ^ 2)
    (h : (resting N m r rs).Plays cap N 0 0) :
    (resting N m r rs).tv N 0 0 ≤
      (planTV (far N m (N - m)) (l.map (rifflePassTV m)) (l'.map fun r => (rifflePassTV m r, slicedTV m v r)) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have h0m : 0 < m := by omega
  have hs := twoPilePartition_sum N m hm.le
  have near := plan_near (P := pileIdealKernel N 2 (caps N m) hs 0)
    (κ := fixedCutDeck hm.le hk le_rfl) (A := passes hs 0) (e := rifflePassTV m)
    (h := fun τ : Deck N => if E (deck (fixedCutDeck hm.le hk le_rfl τ)) then (1 : ℝ) else 0)
    (avg_passes hs 0) (avg_ideal hs 0) (passes_near hs 0 h0m) (resting_near hk hm h0m)
    ((within_event E).comp (fixedCutDeck hm.le hk le_rfl))
    (Involutive.bijective (fixedCutDeck_involutive hm.le hk le_rfl))
    (fun G σ => by
      have e : (fun y => ex (pileIdealKernel N 2 (caps N m) hs 0 y) G) = mix hs 0 G :=
        funext fun y => ex_ideal hs 0 y G
      rw [e, ex_ideal, ex_ideal]; exact congrFun (mix_idem hs 0 G) σ)
    (resting_sliced hs hk hm h2 h3 hv var) l l' (n := rs.length)
    (by simpa using (congrArg List.length split).symm) 1
  rw [avg_cut hm.le hk le_rfl fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event, ← split]
    at near
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm.le, resting_eq hs hm.le hk r rs (by decide) (by decide)
    (by decide)]
  simp only [onePile_same]
  have len : l.length + l'.length - 1 = rs.length := by
    have := congrArg List.length split; simp at this; omega
  rw [planTV, List.length_map, List.length_map, List.map_map, len]
  change _ ≤ _
  simp only [Function.comp_def] at near ⊢
  linarith [(abs_le.mp near).1]

end Shufflemath.HumanTime
