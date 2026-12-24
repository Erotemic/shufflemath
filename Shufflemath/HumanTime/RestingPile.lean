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
  have : (s.factorial : ℝ) ≠ 0 := by positivity
  simp [avg, Fintype.card_perm, this]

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

theorem resting_ge {f : (ι → List ℕ) → ℝ} (h0m : 0 < m) (h0 : ∀ S, 0 ≤ f S) (h1 : ∀ S, f S ≤ 1)
    (r : ℕ) (rs : List ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (σ : Deck N) :
    (fun G => mix hs 0 (swapped hm hk G))^[rs.length]
        (mix hs 0 fun τ => f (onePile a (deck τ))) σ -
        ((((r :: rs).map (rifflePassTV m)).sum : ℚ) : ℝ) ≤
      (restingRounds (m - (N - m)) r rs a b c).expect f (halves hm a b σ) := by
  induction rs generalizing r b c σ with
  | nil =>
    have mem := Script.expect_mem [.stack a b] h0 h1
    rw [restingRounds, Script.expect_append]
    refine le_trans (le_of_eq ?_)
      (left_ge hab hm h0m hs r (fun S => (mem S).1) (fun S => (mem S).2) σ)
    rw [ex_ideal]
    simp only [List.length_nil, iterate_zero, id, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    congr 1
    exact congrArg avg (funext fun q => congrArg f (do_join hab hm _).symm)
  | cons r' rs ih =>
    have mem := Script.expect_mem (.cut a c (m - (N - m)) :: .stack a b ::
      restingRounds (m - (N - m)) r' rs a c b) h0 h1
    rw [restingRounds, Script.expect_append]
    refine le_trans ?_ (left_ge hab hm h0m hs r (fun S => (mem S).1) (fun S => (mem S).2) σ)
    have := ex_mono (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
      ih r' hac hab hbc.symm (fixedCutDeck hm hk le_rfl τ)
    rw [ex_sub_const, ex_ideal] at this
    have step : ∀ τ, Script.expect (.cut a c (m - (N - m)) :: .stack a b ::
        restingRounds (m - (N - m)) r' rs a c b) f (halves hm a b τ) =
        Script.expect (restingRounds (m - (N - m)) r' rs a c b) f
          (halves hm a c (fixedCutDeck hm hk le_rfl τ)) := fun τ =>
      congrArg (Script.expect (restingRounds (m - (N - m)) r' rs a c b) f)
        (do_rest hm hk hab hac hbc τ)
    simp only [step]
    rw [List.length_cons, iterate_succ_apply', List.map_cons, List.sum_cons]
    push_cast at this ⊢
    have e : ∀ x : ℝ, mix hs 0 (swapped hm hk ((fun G => mix hs 0 (swapped hm hk G))^[rs.length]
      (mix hs 0 fun τ => f (onePile a (deck τ))))) σ - x = _ - x := fun x => rfl
    simp only [mix, swapped] at this ⊢
    linarith

/-- Three slots: the riffled pile, the resting pile, and room for the next one. -/
def resting (N m r : ℕ) (rs : List ℕ) : Script (Fin 3) :=
  .cut 0 1 m :: restingRounds (m - (N - m)) r rs 0 1 2

theorem resting_tv_le {cap r r' : ℕ} {rs : List ℕ} (hm : m < N) (hk : N - m ≤ m)
    (h : (resting N m r (r' :: rs)).Plays cap N 0 0) :
    (resting N m r (r' :: rs)).tv N 0 0 ≤ ((exchangeChainTV N m (N - m) (rs.length + 1) +
      ((r :: r' :: rs).map (rifflePassTV m)).sum : ℚ) : ℝ) := by
  refine h.tv_le fun E _ => ?_
  have h0m : 0 < m := by omega
  have hE : ∀ S : Fin 3 → List ℕ, (0 : ℝ) ≤ (if E (S 0) then 1 else 0) ∧
      (if E (S 0) then 1 else 0) ≤ (1 : ℝ) := fun S => by split <;> norm_num
  have real := resting_ge (twoPilePartition_sum N m hm.le) hm.le hk h0m
    (fun S => (hE S).1) (fun S => (hE S).2) r (r' :: rs) (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) 1
  rw [List.length_cons, resting_ideal,
    ideal_eq_run hm h0m (by omega) hk le_rfl] at real
  have ideal := ex_ge_avg (FiniteKernel.run
    (twoPileChainKernel N m (N - m) h0m hm (by omega) hk le_rfl) (rs.length + 1)
    (Dist.pointMass (1 : Deck N))) (fun σ => (hE (onePile 0 (deck σ))).1)
    fun σ => (hE (onePile 0 (deck σ))).2
  rw [twoPileChain_run_pointMass_tv_eq_exchangeChainTV N m (N - m) h0m hm (by omega) hk le_rfl
    (by omega)] at ideal
  simp only [onePile_same, avg, Finset.sum_boole] at ideal real
  change _ ≤ Script.expect _ _ (doCut 0 1 m (newDeck N 0))
  rw [do_split (by decide) hm.le]
  push_cast at real ideal ⊢
  linarith

end Shufflemath.HumanTime
