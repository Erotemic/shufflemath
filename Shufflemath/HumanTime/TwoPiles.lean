module

public import Shufflemath.HumanTime.Passes
public import Shufflemath.FiniteDeck.TwoPileIdealLeg

@[expose] public section

/-!
# Two riffled piles

`twoPiles m k r s R` shuffles `N` cards in piles of `m` and `N - m`: riffle them `r`
and `s` times, swap the bottom `k` cards of the first pile with the top `k` of the
second, and repeat, with `R` swaps in all.  `twoPiles_tv_le` bounds its distance from
uniform by the exact distance of the ideal chain (`exchangeChainTV`) plus the exact
distance of every block of riffles.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

/-! ### Expectations through kernels -/

section Kernels

variable {α β : Type*} [Fintype α] [Fintype β]

lemma ex_apply (μ : Dist α) (K : FiniteKernel α β) (g : β → ℝ) :
    ex (FiniteKernel.apply μ K) g = ex μ fun x => ex (K x) g := by
  classical
  simp only [ex, FiniteKernel.apply_mass, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma ex_pointMass (x : α) (g : α → ℝ) : ex (Dist.pointMass x) g = g x := by
  classical
  rw [ex, Finset.sum_eq_single x] <;> simp +contextual [Dist.mass_pointMass]

lemma ex_comp (K L : FiniteKernel α α) (x : α) (g : α → ℝ) :
    ex (FiniteKernel.comp K L x) g = ex (K x) fun y => ex (L y) g :=
  ex_apply (K x) L g

end Kernels

/-! ### Two piles holding a deck -/

variable {ι : Type*} [DecidableEq ι] {N m k : ℕ} {a b c d : ι}

/-- The top `m` cards of the deck in slot `a`, the others in slot `b`. -/
def halves (hm : m ≤ N) (a b : ι) (σ : Deck N) : ι → List ℕ :=
  update (onePile a (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))) b
    (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))

/-- The two pile sizes. -/
abbrev caps (N m : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then m else N - m

lemma embed_left (hs) (σ : Perm (Fin (caps N m 0))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ (Fin.castLE hm i) = Fin.castLE hm (σ i) := by
  have e : ∀ y : Fin (caps N m 0),
      (blockEnumeration N 2 (caps N m) hs 0 y).val = Fin.castLE hm y := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 0 + y.val = y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 0 σ i
  rwa [e, e] at this

lemma embed_right (hs) (σ : Perm (Fin (N - m))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ ⟨m + j, by omega⟩ = ⟨m + σ j, by omega⟩ := by
  have e : ∀ y : Fin (N - m), (blockEnumeration N 2 (caps N m) hs 1 y).val =
      ⟨m + y, by omega⟩ := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 1 + y.val = m + y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 1 σ j
  rwa [e, e] at this

lemma embed_left_right (hs) (σ : Perm (Fin (caps N m 0))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ ⟨m + j, by omega⟩ = ⟨m + j, by omega⟩ :=
  embedOneDeck_not_block N 2 (caps N m) hs 0 σ _ 1 (by decide)
    ((memBlockCap_iff ..).2 (by
      simp only [prefixCap]; simp; show m ≤ m + j.val ∧ m + j.val < m + (N - m); omega))

lemma embed_right_left (hs) (σ : Perm (Fin (caps N m 1))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ (Fin.castLE hm i) = Fin.castLE hm i :=
  embedOneDeck_not_block N 2 (caps N m) hs 1 σ _ 0 (by decide)
    ((memBlockCap_iff ..).2 (by simp [prefixCap]; exact i.isLt))

/-! ### One phase -/

variable {f : (ι → List ℕ) → ℝ}

lemma ex_ideal {p : ℕ} {n : Fin p → ℕ} (hs) (i : Fin p) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealKernel N p n hs i σ) G = avg fun q => G ((embedOneDeck N p n hs i q).trans σ) := by
  rw [pileIdealKernel, permutationActionKernel_eq_map, ex_map, pileIdealNoise, ex_map, ex_uniform,
    avg, Fintype.card_perm, Fintype.card_fin]

lemma left_ge (hab : a ≠ b) (hm : m ≤ N) (h0m : 0 < m) (hs) (r : ℕ) {G : Deck N → ℝ} {w δ : ℝ}
    (hG : Within w G) (below : ∀ τ, G τ - δ ≤ f (halves hm a b τ)) (σ : Deck N) :
    ex (pileIdealKernel N 2 (caps N m) hs 0 σ) G - (w * (rifflePassTV m r : ℚ) + δ) ≤
      Script.expect (List.replicate r (.riffle a)) f (halves hm a b σ) := by
  rw [ex_ideal]
  refine passes_ge a r (halves hm a b σ) (fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))
    (by rw [halves, update_of_ne hab, onePile_same]) h0m (hG.comp _)
    fun q => (below _).trans (le_of_eq ?_)
  congr 1
  rw [halves, halves, onePile, onePile, update_comm hab.symm, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact congrArg (fun x => (σ x : ℕ)) (embed_left hs q i hm)
  · congr 1; funext j
    exact congrArg (fun x => (σ x : ℕ)) (embed_left_right hs q j hm)

lemma right_ge (hm : m < N) (hs) (r : ℕ) {G : Deck N → ℝ} {w δ : ℝ}
    (hG : Within w G) (below : ∀ τ, G τ - δ ≤ f (halves hm.le a b τ)) (σ : Deck N) :
    ex (pileIdealKernel N 2 (caps N m) hs 1 σ) G - (w * (rifflePassTV (N - m) r : ℚ) + δ) ≤
      Script.expect (List.replicate r (.riffle b)) f (halves hm.le a b σ) := by
  rw [ex_ideal]
  refine passes_ge b r (halves hm.le a b σ)
    (fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))
    (by rw [halves, update_self]) (by omega) (hG.comp _)
    fun q => (below _).trans (le_of_eq ?_)
  congr 1
  rw [halves, halves, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact congrArg (fun x => (σ x : ℕ)) (embed_right_left hs q i hm.le)
  · congr 1; funext j
    exact congrArg (fun x => (σ x : ℕ)) (embed_right hs q j hm.le)

/-- Riffle both piles, `r.1` and `r.2` times. -/
def phase (a b : ι) (r : ℕ × ℕ) : Script ι :=
  List.replicate r.1 (.riffle a) ++ List.replicate r.2 (.riffle b)

/-- Distance of one phase from uniform piles. -/
def phaseTV (N m : ℕ) (r : ℕ × ℕ) : ℚ := rifflePassTV m r.1 + rifflePassTV (N - m) r.2

lemma phase_ge (hab : a ≠ b) (hm : m < N) (h0m : 0 < m) (hs) (r : ℕ × ℕ) {G : Deck N → ℝ}
    {w δ : ℝ} (hG : Within w G) (below : ∀ τ, G τ - δ ≤ f (halves hm.le a b τ)) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G - (w * (phaseTV N m r : ℚ) + δ) ≤
      (phase a b r).expect f (halves hm.le a b σ) := by
  have e : ex (pileIdealProtocol N 2 (caps N m) hs σ) G =
      ex (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
        ex (pileIdealKernel N 2 (caps N m) hs 1 τ) G := by
    change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
    rw [FiniteKernel.comp_id_right, ex_comp]; rfl
  rw [e, phase, Script.expect_append]
  refine le_trans (le_of_eq ?_) (left_ge hab hm.le h0m hs r.1 (hG.ex _)
    (fun τ => right_ge hm hs r.2 hG below τ) σ)
  rw [phaseTV]; push_cast; ring

/-! ### The exchange -/

/-- Bottom `k` of pile `a` for top `k` of pile `b`; the piles end in slots `a` and `c`. -/
def exchange (a b c d : ι) (m k : ℕ) : Script ι :=
  [.cut a c (m - k), .cut b d k, .stack a b, .stack c d]

/-- Top `m` cards after the exchange. -/
lemma left_of_cut (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Deck N) :
    (List.ofFn fun i : Fin m => (fixedCutDeck hm hk0 hk1 σ (Fin.castLE hm i) : ℕ)) =
      (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)).take (m - k) ++
        (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ)).take k := by
  have app : ∀ x, fixedCutDeck hm hk0 hk1 σ x = σ (tpSwapCore N m k hm hk0 hk1 x) := fun _ => rfl
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_take, List.length_take,
    List.length_ofFn, app]
  split
  · rw [tpSwapCore_of_else _ _ _ _ _ _ (by simp; omega)]
  · rw [tpSwapCore_of_blockA _ _ _ _ _ _ (by simp; omega)]
    congr 3; simp; omega

/-- The other cards after the exchange. -/
lemma right_of_cut (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Deck N) :
    (List.ofFn fun j : Fin (N - m) => (fixedCutDeck hm hk0 hk1 σ ⟨m + j, by omega⟩ : ℕ)) =
      (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)).drop (m - k) ++
        (List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ)).drop k := by
  have app : ∀ x, fixedCutDeck hm hk0 hk1 σ x = σ (tpSwapCore N m k hm hk0 hk1 x) := fun _ => rfl
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.length_ofFn] at h1
  simp only [List.getElem_ofFn, List.getElem_append, List.getElem_drop, List.length_drop,
    List.length_ofFn, app]
  split
  · rw [tpSwapCore_of_blockB _ _ _ _ _ _ (by simp; omega)]
    congr 3; simp; omega
  · rw [tpSwapCore_of_else _ _ _ _ _ _ (by simp; omega)]
    congr 3; simp; omega

lemma do_exchange (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (σ : Deck N) :
    (exchange a b c d m k).expect f (halves hm a b σ) =
      f (halves hm a c (fixedCutDeck hm hk0 hk1 σ)) := by
  change f _ = f _
  congr 1
  rw [halves, halves, left_of_cut, right_of_cut]
  funext x
  simp only [doStack, doCut, onePile, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab, hac, had, hab.symm, hbc]
  by_cases xb : x = b
  · subst xb; simp [xa, hbd, hbc]
  by_cases xc : x = c
  · subst xc; simp [xa, xb, hab, hab.symm, hcd, had.symm, hbd.symm, hbc]
  by_cases xd : x = d
  · subst xd; simp [xa, xc]
  · simp [xa, xb, xc, xd]

/-! ### The whole script -/

/-- A phase, an exchange, a phase, ..., a phase and one stack. -/
def rounds (m k : ℕ) : ℕ × ℕ → List (ℕ × ℕ) → ι → ι → ι → ι → Script ι
  | r, [], a, b, _, _ => phase a b r ++ [.stack a b]
  | r, r' :: rs, a, b, c, d =>
    phase a b r ++ (exchange a b c d m k ++ rounds m k r' rs a c b d)

/-- What a statistic can still vary by after a phase with `R` exchanges to come, if `R - 1`
of the ideal exchanges leave distance `q (R - 1)`. -/
def width (q : ℕ → ℚ) (R : ℕ) : ℚ := if R ≤ 1 then 1 else min 1 (2 * q (R - 1))

/-- Total loss when phase after phase misses uniform piles by `e`. -/
def loss (q : ℕ → ℚ) : List ℚ → ℚ
  | [] => 0
  | e :: es => width q es.length * e + loss q es

/-- Expectation of `G` after one ideal phase and one exchange. -/
noncomputable def idealRound (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hs : ∑ i, caps N m i = N) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  ex (pileIdealProtocol N 2 (caps N m) hs σ) fun τ => G (fixedCutDeck hm hk0 hk1 τ)

lemma do_join (hab : a ≠ b) (hm : m ≤ N) (σ : Deck N) :
    doStack a b (halves hm a b σ) = onePile a (deck σ) := by
  have e : deck σ = (List.ofFn fun i : Fin m => (σ (Fin.castLE hm i) : ℕ)) ++
      List.ofFn fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ) := by
    apply List.ext_getElem (by simp [deck]; omega)
    intro i h1 h2
    simp only [deck, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split
    · rfl
    · congr 3; omega
  rw [e, halves]
  funext x
  simp only [doStack, onePile, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab]
  by_cases xb : x = b
  · subst xb; simp [xa]
  · simp [xa, xb]

lemma do_split (hab : a ≠ b) (hm : m ≤ N) :
    doCut a b m (newDeck N a) = halves hm a b (1 : Deck N) := by
  have := do_join hab hm (1 : Deck N)
  have e : List.range N = deck (1 : Deck N) := by
    apply List.ext_getElem <;> simp [deck]
  rw [newDeck, e, ← this]
  funext x
  simp only [doCut, doStack, halves, onePile, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab, List.take_left']
  by_cases xb : x = b
  · subst xb; simp [xa, hab, List.drop_left']
  · simp [xa, xb]

theorem rounds_ge (hm : m < N) (h0m : 0 < m) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (hs)
    {g : Deck N → ℝ} (hg : Within 1 g) {q : ℕ → ℚ}
    (hq : ∀ R, Within (width q (R + 1) : ℚ) ((idealRound hm.le hk0 hk1 hs)^[R]
      fun σ => ex (pileIdealProtocol N 2 (caps N m) hs σ) g))
    (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) (hf : ∀ τ, g τ = f (onePile a (deck τ)))
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (σ : Deck N) :
    (idealRound hm.le hk0 hk1 hs)^[rs.length]
        (fun σ => ex (pileIdealProtocol N 2 (caps N m) hs σ) g) σ -
        (loss q ((r :: rs).map (phaseTV N m)) : ℚ) ≤
      (rounds m k r rs a b c d).expect f (halves hm.le a b σ) := by
  induction rs generalizing r b c d σ with
  | nil =>
    rw [rounds, Script.expect_append]
    refine le_trans (le_of_eq ?_) (phase_ge hab hm h0m hs r (δ := 0) hg (fun τ => ?_) σ)
    · simp [loss, width]
    · rw [sub_zero, hf]; exact (congrArg f (do_join hab hm.le τ)).ge
  | cons r' rs ih =>
    rw [rounds, Script.expect_append]
    refine le_trans (le_of_eq ?_) (phase_ge hab hm h0m hs r
      ((hq rs.length).comp (fixedCutDeck hm.le hk0 hk1))
      (δ := (loss q ((r' :: rs).map (phaseTV N m)) : ℚ)) (fun τ => ?_) σ)
    · rw [List.length_cons, iterate_succ_apply', idealRound, List.map_cons, loss]
      simp
    · rw [Script.expect_append, do_exchange hab hac had hbc hbd hcd hm.le hk0 hk1]
      exact ih r' hac hab had hbc.symm hcd hbd _

/-- The ideal rounds are the exchange chain. -/
lemma ideal_eq_run (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (R : ℕ) (G : Deck N → ℝ) (σ : Deck N) :
    (idealRound hm.le hk0 hk1 (twoPilePartition_sum N m hm.le))^[R + 1]
        (fun σ => ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) σ) G) σ =
      ex (FiniteKernel.run (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1)
        (Dist.pointMass σ)) G := by
  rw [← twoPileFamily_ideal_side_eq_run h0m hm h0k hk0 hk1 R (fun _ => 0), ex_apply, ex_apply,
    ex_pointMass]
  generalize R + 1 = R
  generalize (fun σ => ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) σ) G)
    = H
  induction R generalizing H with
  | zero => exact (ex_pointMass σ H).symm
  | succ R ih =>
    rw [iterate_succ_apply, ih, twoPileInterleaveIdeal_succ, ex_comp]
    congr 1; funext τ
    rw [ex_comp, idealRound]
    congr 1; funext υ
    exact (ex_pointMass _ H).symm

/-- After `R` ideal exchanges a statistic varies by at most twice the chain's distance. -/
lemma ideal_within (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {g : Deck N → ℝ} (hg : Within 1 g) (R : ℕ) :
    Within (width (exchangeChainTV N m k) (R + 1) : ℚ)
      ((idealRound hm.le hk0 hk1 (twoPilePartition_sum N m hm.le))^[R]
        fun σ => ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) σ) g) := by
  cases R with
  | zero => simpa [width] using hg.ex _
  | succ R =>
    have run : (idealRound hm.le hk0 hk1 (twoPilePartition_sum N m hm.le))^[R + 1]
        (fun σ => ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) σ) g) =
        fun σ => ex (FiniteKernel.run (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1)
          (Dist.pointMass σ)) g :=
      funext fun σ => ideal_eq_run hm h0m h0k hk0 hk1 R g σ
    rw [run]
    have neg : Within 1 fun σ => -g σ := by
      obtain ⟨lo, h⟩ := hg
      exact ⟨-lo - 1, fun x => ⟨by linarith [(h x).2], by linarith [(h x).1]⟩⟩
    have low := fun σ => ex_ge_avg (FiniteKernel.run
      (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1) (Dist.pointMass σ)) hg
    have high := fun σ => ex_ge_avg (FiniteKernel.run
      (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1) (Dist.pointMass σ)) neg
    simp only [twoPileChain_run_pointMass_tv_eq_exchangeChainTV N m k h0m hm h0k hk0 hk1
      (by omega : k ≤ min m (N - m)), one_mul] at low high
    have e1 : avg (fun σ => -g σ) = -avg g := by simp [avg, neg_div]
    have e2 : ∀ p : Dist (Deck N), ex p (fun σ => -g σ) = -ex p g := fun p => by simp [ex]
    simp only [e1, e2] at high
    rw [width, ite_eq_right (by omega), Nat.add_sub_cancel]
    push_cast
    rcases min_choice (1 : ℝ) (2 * (exchangeChainTV N m k (R + 1) : ℚ)) with h | h <;> rw [h]
    · exact hg.ex _
    · exact ⟨avg g - (exchangeChainTV N m k (R + 1) : ℚ), fun σ =>
        ⟨low σ, by linarith [high σ]⟩⟩

/-- An event, as a statistic of decks. -/
lemma within_event (E : List ℕ → Prop) [DecidablePred E] :
    Within 1 fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0 :=
  ⟨0, fun σ => by dsimp only; split <;> norm_num⟩

/-- If `g` is the indicator of an event, its ideal expectation is near its share of decks. -/
lemma event_ge (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (R : ℕ)
    (E : List ℕ → Prop) [DecidablePred E] :
    (Finset.univ.filter fun σ : Deck N => E (deck σ)).card / N.factorial -
        (exchangeChainTV N m k (R + 1) : ℚ) ≤
      (idealRound hm.le hk0 hk1 (twoPilePartition_sum N m hm.le))^[R + 1]
        (fun σ => ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) σ)
          fun τ => if E (deck τ) then (1 : ℝ) else 0) 1 := by
  rw [ideal_eq_run hm h0m h0k hk0 hk1]
  have := ex_ge_avg (FiniteKernel.run (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1)
    (Dist.pointMass (1 : Deck N))) (within_event E)
  rw [twoPileChain_run_pointMass_tv_eq_exchangeChainTV N m k h0m hm h0k hk0 hk1 (by omega)] at this
  simpa only [avg, Finset.sum_boole, one_mul] using this

/-- Four slots: two piles and two places to put cut-off cards. -/
def twoPiles (m k : ℕ) (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) : Script (Fin 4) :=
  .cut 0 1 m :: rounds m k r rs 0 1 2 3

theorem twoPiles_tv_le {cap : ℕ} {r r' : ℕ × ℕ} {rs : List (ℕ × ℕ)} (hm : m < N) (h0m : 0 < m)
    (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (h : (twoPiles m k r (r' :: rs)).Plays cap N 0 0) :
    (twoPiles m k r (r' :: rs)).tv N 0 0 ≤ ((exchangeChainTV N m k (rs.length + 1) +
      loss (exchangeChainTV N m k) ((r :: r' :: rs).map (phaseTV N m)) : ℚ) : ℝ) := by
  refine h.tv_le fun E _ => ?_
  have real := rounds_ge hm h0m hk0 hk1 (twoPilePartition_sum N m hm.le) (within_event E)
    (ideal_within hm h0m h0k hk0 hk1 (within_event E)) r (r' :: rs)
    (f := fun S : Fin 4 → List ℕ => if E (S 0) then 1 else 0) (a := 0) (b := 1) (c := 2) (d := 3)
    (fun τ => by simp only [onePile_same])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
  have ideal := event_ge hm h0m h0k hk0 hk1 rs.length E
  change _ ≤ Script.expect _ _ (doCut 0 1 m (newDeck N 0))
  rw [do_split (by decide) hm.le]
  rw [List.length_cons] at real
  refine le_trans (le_trans (le_of_eq ?_) (sub_le_sub_right ideal _)) real
  push_cast; ring

end Shufflemath.HumanTime
