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

/-- Average over all orders of one pile. -/
noncomputable def mix (hs : ∑ i, caps N m i = N) (i : Fin 2) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  avg fun q => G ((embedOneDeck N 2 (caps N m) hs i q).trans σ)

lemma avg_mul_left {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (p * q)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulLeft p) g)

lemma avg_mul_right {s : ℕ} (p : Perm (Fin s)) (g : Perm (Fin s) → ℝ) :
    avg (fun q => g (q * p)) = avg g := by
  rw [avg, avg]; exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight p) g)

lemma avg_const {s : ℕ} (x : ℝ) : avg (fun _ : Perm (Fin s) => x) = x := by
  have : (Fintype.card (Perm (Fin s)) : ℝ) ≠ 0 := by positivity
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

variable (hs : ∑ i, caps N m i = N)

/-- A permutation that fixes the second pile reorders the first. -/
lemma exists_left (hm : m ≤ N) (π : Perm (Fin N)) (h : ∀ x : Fin N, m ≤ x → π x = x) :
    ∃ q, embedOneDeck N 2 (caps N m) hs 0 q = π := by
  have low : ∀ x : Fin N, (x : ℕ) < m → (π x : ℕ) < m := fun x hx => by
    by_contra c
    have := π.injective (h (π x) (by omega))
    omega
  let f : Fin m → Fin m := fun i => ⟨π (Fin.castLE hm i), low _ i.isLt⟩
  have inj : Injective f := fun i j e => by
    have v : (f i : ℕ) = f j := congrArg Fin.val e
    have : π (Fin.castLE hm i) = π (Fin.castLE hm j) := Fin.ext v
    simpa using π.injective this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  ext x
  by_cases hx : (x : ℕ) < m
  · exact congrArg Fin.val (embed_left hs _ ⟨x, hx⟩ hm)
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by
      ext; simp; omega
    rw [h x (by omega), e, embed_left_right hs _ _ hm]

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
  refine (congrArg avg (funext fun p => ?_)).trans (avg_const _)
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
  refine (congrArg avg (funext fun p => ?_)).trans (avg_const _)
  obtain ⟨p', hp⟩ := exists_conj hs hm hk p
  refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_left p' _)
  refine congrArg G ?_
  rw [embedOneDeck_mul, ← hp]
  change σ * _ * _ * _ = σ * _ * (_ * _ * _ * _)
  have e : ∀ x y : Perm (Fin N), twoPileSwap N m (N - m) hm hk le_rfl *
      (twoPileSwap N m (N - m) hm hk le_rfl * x) = x := fun x _ => by
    rw [← mul_assoc, swap_sq, one_mul]
  simp only [mul_assoc, e _ 1]

lemma ideal_eq_mix (G : Deck N → ℝ) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G = mix hs 0 (mix hs 1 G) σ := by
  change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
  rw [FiniteKernel.comp_id_right, ex_comp]
  refine (ex_ideal hs 0 σ _).trans (congrArg avg (funext fun q => ex_ideal hs 1 _ G))

lemma mix_idem (G : Deck N → ℝ) : mix hs 0 (mix hs 0 G) = mix hs 0 G := by
  funext σ
  simp only [mix]
  refine (congrArg avg (funext fun p => ?_)).trans (avg_const _)
  refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_left p _)
  refine congrArg G ?_
  rw [embedOneDeck_mul]; rfl

include hm in
lemma mix_comm (G : Deck N → ℝ) : mix hs 0 (mix hs 1 G) = mix hs 1 (mix hs 0 G) := by
  funext σ
  simp only [mix, avg, ← Finset.sum_div]
  rw [Finset.sum_comm, div_right_comm]
  congr 2
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  ext x
  change (σ (embedOneDeck N 2 (caps N m) hs 0 q (embedOneDeck N 2 (caps N m) hs 1 p x)) : ℕ) =
    σ (embedOneDeck N 2 (caps N m) hs 1 p (embedOneDeck N 2 (caps N m) hs 0 q x))
  by_cases hx : (x : ℕ) < m
  · have e : x = Fin.castLE hm ⟨x, hx⟩ := rfl
    rw [e, embed_right_left hs p _ hm, embed_left hs q _ hm, embed_right_left hs p _ hm]
  · have e : x = ⟨m + (⟨x - m, by omega⟩ : Fin (N - m)), by simp; omega⟩ := by
      ext; simp; omega
    rw [e, embed_left_right hs q _ hm, embed_right hs p _ hm, embed_left_right hs q _ hm]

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

/-- Three slots: the riffled pile, the resting pile, and room for the next one. -/
def resting (N m r : ℕ) (rs : List ℕ) : Script (Fin 3) :=
  .cut 0 1 m :: restingRounds (m - (N - m)) r rs 0 1 2

theorem resting_tv_le {cap r : ℕ} {rs : List ℕ} (l l' : List ℕ) (split : r :: rs = l ++ l')
    (hm : m < N) (hk : N - m ≤ m) (h : (resting N m r rs).Plays cap N 0 0) :
    (resting N m r rs).tv N 0 0 ≤
      (planTV (far N m (N - m)) (l.map (rifflePassTV m)) (l'.map (rifflePassTV m)) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have h0m : 0 < m := by omega
  have hs := twoPilePartition_sum N m hm.le
  have near := plan_near (P := pileIdealKernel N 2 (caps N m) hs 0)
    (κ := fixedCutDeck hm.le hk le_rfl) (A := passes hs 0) (e := rifflePassTV m)
    (h := fun τ : Deck N => if E (deck (fixedCutDeck hm.le hk le_rfl τ)) then (1 : ℝ) else 0)
    (avg_passes hs 0) (avg_ideal hs 0) (passes_near hs 0 h0m) (resting_near hk hm h0m)
    ((within_event E).comp (fixedCutDeck hm.le hk le_rfl)) l l' (n := rs.length)
    (by simpa using (congrArg List.length split).symm) 1
  rw [avg_cut hm.le hk le_rfl fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event, ← split]
    at near
  change _ ≤ Script.expect _ _ (doCut 0 1 m (newDeck N 0))
  rw [do_split (by decide) hm.le, resting_eq hs hm.le hk r rs (by decide) (by decide)
    (by decide)]
  simp only [onePile_same]
  have len : l.length + l'.length - 1 = rs.length := by
    have := congrArg List.length split; simp at this; omega
  rw [planTV, List.length_map, List.length_map, len]
  linarith [(abs_le.mp near).1]

end Shufflemath.HumanTime
