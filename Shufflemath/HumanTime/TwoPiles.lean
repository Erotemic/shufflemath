module

public import Shufflemath.HumanTime.Damping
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

lemma embed_left (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 0))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ (Fin.castLE hm i) = Fin.castLE hm (σ i) := by
  have e : ∀ y : Fin (caps N m 0),
      (blockEnumeration N 2 (caps N m) hs 0 y).val = Fin.castLE hm y := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 0 + y.val = y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 0 σ i
  rwa [e, e] at this

lemma embed_right (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (N - m))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ ⟨m + j, by omega⟩ = ⟨m + σ j, by omega⟩ := by
  have e : ∀ y : Fin (N - m), (blockEnumeration N 2 (caps N m) hs 1 y).val =
      ⟨m + y, by omega⟩ := fun y =>
    Fin.ext (show prefixCap 2 (caps N m) 1 + y.val = m + y.val by simp [prefixCap])
  have := embedOneDeck_eval_subtype N 2 (caps N m) hs 1 σ j
  rwa [e, e] at this

lemma embed_left_right (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 0))) (j : Fin (N - m)) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 0 σ ⟨m + j, by omega⟩ = ⟨m + j, by omega⟩ :=
  embedOneDeck_not_block N 2 (caps N m) hs 0 σ _ 1 (by decide)
    ((memBlockCap_iff ..).2 (by
      simp only [prefixCap]; simp; show m ≤ m + j.val ∧ m + j.val < m + (N - m); omega))

lemma embed_right_left (hs : ∑ i, caps N m i = N) (σ : Perm (Fin (caps N m 1))) (i : Fin m) (hm : m ≤ N) :
    embedOneDeck N 2 (caps N m) hs 1 σ (Fin.castLE hm i) = Fin.castLE hm i :=
  embedOneDeck_not_block N 2 (caps N m) hs 1 σ _ 0 (by decide)
    ((memBlockCap_iff ..).2 (by simp [prefixCap]; exact i.isLt))

/-! ### One phase -/

variable {f : (ι → List ℕ) → ℝ}

lemma ex_ideal {p : ℕ} {n : Fin p → ℕ} (hs) (i : Fin p) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealKernel N p n hs i σ) G = avg fun q => G ((embedOneDeck N p n hs i q).trans σ) := by
  rw [pileIdealKernel, permutationActionKernel_eq_map, ex_map, pileIdealNoise, ex_map, ex_uniform,
    avg]

/-- `r` passes over pile `i`, as a move on decks. -/
noncomputable def passes (hs : ∑ i, caps N m i = N) (i : Fin 2) (r : ℕ) :
    FiniteKernel (Deck N) (Deck N) := fun σ =>
  (powConv (singleRiffleLaw (caps N m i)) r).map fun q =>
    (embedOneDeck N 2 (caps N m) hs i q).trans σ

lemma left_eq (hab : a ≠ b) (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ) (σ : Deck N) :
    Script.expect (List.replicate r (.riffle a)) f (halves hm a b σ) =
      ex (passes hs 0 r σ) fun τ => f (halves hm a b τ) := by
  rw [expect_passes a r f (halves hm a b σ) (fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))
    (by rw [halves, update_of_ne hab, onePile_same]), passes, ex_map]
  congr 1; funext q; congr 1
  rw [halves, halves, onePile, onePile, update_comm hab.symm, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact (congrArg (fun x => (σ x : ℕ)) (embed_left hs q i hm)).symm
  · congr 1; funext j
    exact (congrArg (fun x => (σ x : ℕ)) (embed_left_right hs q j hm)).symm

lemma right_eq (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ) (σ : Deck N) :
    Script.expect (List.replicate r (.riffle b)) f (halves hm a b σ) =
      ex (passes hs 1 r σ) fun τ => f (halves hm a b τ) := by
  rw [expect_passes b r f (halves hm a b σ) (fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))
    (by rw [halves, update_self]), passes, ex_map]
  congr 1; funext q; congr 1
  rw [halves, halves, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact (congrArg (fun x => (σ x : ℕ)) (embed_right_left hs q i hm)).symm
  · congr 1; funext j
    exact (congrArg (fun x => (σ x : ℕ)) (embed_right hs q j hm)).symm

lemma passes_near (hs : ∑ i, caps N m i = N) (i : Fin 2) (hi : 0 < caps N m i) (r : ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |ex (passes hs i r σ) G - ex (pileIdealKernel N 2 (caps N m) hs i σ) G| ≤
      w * (rifflePassTV (caps N m i) r : ℚ) := by
  rw [passes, ex_map, ex_ideal, rifflePassTV_eq_tv _ hi r]
  exact abs_ex_sub_avg_le _ (hG.comp _)

/-- Reordering positions at random keeps the uniform law. -/
lemma avg_act {β : Type*} [Fintype β] (p : Dist β) (E : β → Perm (Fin N)) (G : Deck N → ℝ) :
    avg (fun σ : Deck N => ex p fun q => G ((E q).trans σ)) = avg G := by
  have one : ∀ q, ∑ σ : Deck N, G ((E q).trans σ) = ∑ σ, G σ := fun q =>
    Equiv.sum_comp (Equiv.mulRight (E q)) G
  simp only [avg, ex]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, one]
  rw [← Finset.sum_mul, sum_mass, one_mul]

lemma avg_passes (hs : ∑ i, caps N m i = N) (i : Fin 2) (r : ℕ) (G : Deck N → ℝ) :
    avg (fun σ => ex (passes (m := m) hs i r σ) G) = avg G := by
  simp only [passes, ex_map]; exact avg_act _ _ G

lemma avg_ideal (hs : ∑ i, caps N m i = N) (i : Fin 2) (G : Deck N → ℝ) :
    avg (fun σ => ex (pileIdealKernel N 2 (caps N m) hs i σ) G) = avg G := by
  simp only [pileIdealKernel, permutationActionKernel_eq_map, ex_map]; exact avg_act _ _ G

/-- Riffle both piles, `r.1` and `r.2` times. -/
def phase (a b : ι) (r : ℕ × ℕ) : Script ι :=
  List.replicate r.1 (.riffle a) ++ List.replicate r.2 (.riffle b)

noncomputable def phaseKernel (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) :
    FiniteKernel (Deck N) (Deck N) := FiniteKernel.comp (passes hs 0 r.1) (passes hs 1 r.2)

/-- Distance of one phase from uniform piles. -/
def phaseTV (N m : ℕ) (r : ℕ × ℕ) : ℚ := rifflePassTV m r.1 + rifflePassTV (N - m) r.2

lemma phase_eq (hab : a ≠ b) (hm : m ≤ N) (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) (σ : Deck N) :
    (phase a b r).expect f (halves hm a b σ) =
      ex (phaseKernel hs r σ) fun τ => f (halves hm a b τ) := by
  rw [phase, Script.expect_append, left_eq hab hm hs, phaseKernel, ex_comp]
  congr 1; funext τ
  exact right_eq hm hs r.2 τ

lemma ex_protocol (hs : ∑ i, caps N m i = N) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) G =
      ex (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
        ex (pileIdealKernel N 2 (caps N m) hs 1 τ) G := by
  change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
  rw [FiniteKernel.comp_id_right, ex_comp]; rfl

lemma phase_near (hm : m < N) (h0m : 0 < m) (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ) (G : Deck N → ℝ) (w : ℝ)
    (hG : Within w G) (σ : Deck N) :
    |ex (phaseKernel hs r σ) G - ex (pileIdealProtocol N 2 (caps N m) hs σ) G| ≤
      w * (phaseTV N m r : ℚ) := by
  rw [phaseKernel, ex_comp, ex_protocol, phaseTV]
  have x := abs_ex_sub_le (passes hs 0 r.1 σ)
    (passes_near hs 1 (show 0 < N - m by omega) r.2 G w hG)
  have y := passes_near hs 0 (show 0 < m from h0m) r.1 _ w
    (hG.ex (pileIdealKernel N 2 (caps N m) hs 1)) σ
  push_cast
  refine (abs_sub_le _ _ _).trans ((add_le_add x y).trans (le_of_eq ?_))
  change w * (rifflePassTV (N - m) r.2 : ℚ) + w * (rifflePassTV m r.1 : ℚ) = _
  ring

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

/-- One ideal phase and one exchange. -/
noncomputable abbrev idealRound (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hs : ∑ i, caps N m i = N) : (Deck N → ℝ) → Deck N → ℝ :=
  idealStep (pileIdealProtocol N 2 (caps N m) hs) (fixedCutDeck hm hk0 hk1)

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

/-- The script is a plan in the sense of `plan_near`. -/
theorem rounds_eq (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (hs : ∑ i, caps N m i = N) (r : ℕ × ℕ)
    (rs : List (ℕ × ℕ)) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (σ : Deck N) :
    (rounds m k r rs a b c d).expect f (halves hm a b σ) =
      plan (fixedCutDeck hm hk0 hk1) (phaseKernel hs)
        (fun τ => f (onePile a (deck (fixedCutDeck hm hk0 hk1 τ)))) (r :: rs) σ := by
  induction rs generalizing r b c d σ with
  | nil =>
    rw [rounds, Script.expect_append, phase_eq hab hm hs, plan]
    congr 1; funext τ
    rw [plan, fixedCutDeck_involutive]
    exact congrArg f (do_join hab hm τ)
  | cons r' rs ih =>
    rw [rounds, Script.expect_append, phase_eq hab hm hs, plan]
    congr 1; funext τ
    rw [Script.expect_append, do_exchange hab hac had hbc hbd hcd hm hk0 hk1]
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
    rw [ex_comp]
    change ex _ _ = _
    congr 1; funext υ
    exact (ex_pointMass _ H).symm

lemma avg_cut (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (G : Deck N → ℝ) :
    avg (fun σ => G (fixedCutDeck hm hk0 hk1 σ)) = avg G := by
  simp only [avg]
  exact congrArg (· / _) (Equiv.sum_comp (Equiv.mulRight (twoPileSwap N m k hm hk0 hk1)) G)

/-- Distance of the ideal plan from uniform after `n` exchanges. -/
def far (N m k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => exchangeChainTV N m k (n + 1)

lemma ideal_near (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) (n : ℕ)
    (G : Deck N → ℝ) (w : ℝ) (hG : Within w G) (σ : Deck N) :
    |(idealRound hm.le hk0 hk1 (twoPilePartition_sum N m hm.le))^[n + 1] G σ - avg G| ≤
      w * (far N m k n : ℚ) := by
  cases n with
  | zero => simpa [far] using one_step_near hG σ
  | succ n =>
    rw [iterate_succ_apply]
    have run := ideal_eq_run hm h0m h0k hk0 hk1 n (fun τ => G (fixedCutDeck hm.le hk0 hk1 τ)) σ
    refine (congrArg (|· - avg G|) run).trans_le ?_
    rw [← avg_cut hm.le hk0 hk1 G, far, ← twoPileChain_run_pointMass_tv_eq_exchangeChainTV N m k
      h0m hm h0k hk0 hk1 (by omega) n σ]
    exact abs_ex_sub_avg_le _ (hG.comp _)

/-- An event, as a statistic of decks. -/
lemma within_event (E : List ℕ → Prop) [DecidablePred E] :
    Within 1 fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0 :=
  ⟨0, fun σ => by dsimp only; split <;> norm_num⟩

lemma avg_event (E : List ℕ → Prop) [DecidablePred E] :
    avg (fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0) =
      (Finset.univ.filter fun σ : Deck N => E (deck σ)).card / N.factorial := by
  rw [avg, Finset.sum_boole, Fintype.card_perm, Fintype.card_fin]

/-- Total bound for phase errors `l` before and `l'` after a split. -/
def planTV (q : ℕ → ℚ) (l l' : List ℚ) : ℚ :=
  q (l.length + l'.length - 1) + early q l'.length l'.sum l + late q l.length l'

/-- Four slots: two piles and two places to put cut-off cards. -/
def twoPiles (m k : ℕ) (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) : Script (Fin 4) :=
  .cut 0 1 m :: rounds m k r rs 0 1 2 3

theorem twoPiles_tv_le {cap : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} (l l' : List (ℕ × ℕ))
    (split : r :: rs = l ++ l') (hm : m < N) (h0m : 0 < m)
    (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (h : (twoPiles m k r rs).Plays cap N 0 0) :
    (twoPiles m k r rs).tv N 0 0 ≤
      (planTV (far N m k) (l.map (phaseTV N m)) (l'.map (phaseTV N m)) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have hs := twoPilePartition_sum N m hm.le
  have near := plan_near (P := pileIdealProtocol N 2 (caps N m) hs)
    (κ := fixedCutDeck hm.le hk0 hk1) (A := phaseKernel hs) (e := phaseTV N m)
    (h := fun τ : Deck N => if E (deck (fixedCutDeck hm.le hk0 hk1 τ)) then (1 : ℝ) else 0)
    (fun r G => by
      simp only [phaseKernel, ex_comp]
      exact (avg_passes hs 0 r.1 _).trans (avg_passes hs 1 r.2 G))
    (fun G => by
      simp only [ex_protocol]; exact (avg_ideal hs 0 _).trans (avg_ideal hs 1 G))
    (phase_near hm h0m hs) (ideal_near hm h0m h0k hk0 hk1)
    ((within_event E).comp (fixedCutDeck hm.le hk0 hk1)) l l' (n := rs.length)
    (by simpa using (congrArg List.length split).symm) 1
  rw [avg_cut hm.le hk0 hk1 fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event, ← split]
    at near
  change _ ≤ Script.expect _ _ (doCut 0 1 m (newDeck N 0))
  rw [do_split (by decide) hm.le, rounds_eq hm.le hk0 hk1 hs r rs (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  have len : l.length + l'.length - 1 = rs.length := by
    have := congrArg List.length split; simp at this; omega
  rw [planTV, List.length_map, List.length_map, len]
  linarith [(abs_le.mp near).1]

end Shufflemath.HumanTime
