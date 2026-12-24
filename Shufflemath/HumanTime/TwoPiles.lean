module

public import Shufflemath.HumanTime.Piles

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

variable {ι : Type*} [DecidableEq ι] {N m k : ℕ} {a b c d : ι} {f : (ι → List ℕ) → ℝ}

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
def planTV (q : ℕ → ℚ) (l : List ℚ) (l' : List (ℚ × ℚ)) : ℚ :=
  q (l.length + l'.length - 1) + early q l'.length (l'.map Prod.fst).sum l + late q l.length l'

/-- Four slots: two piles, each with a place to its right for the cards cut off it. -/
def twoPiles (m k : ℕ) (r : ℕ × ℕ) (rs : List (ℕ × ℕ)) : Script (Fin 4) :=
  .cut 0 2 m :: rounds m k r rs 0 2 1 3

theorem twoPiles_tv_le {cap : ℕ} {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} (l l' : List (ℕ × ℕ))
    (split : r :: rs = l ++ l') (hm : m < N) (h0m : 0 < m)
    (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m) {v : ℚ} (v0 : Junction (m - k) k v)
    (v1 : Junction k (N - m - k) v) (h : (twoPiles m k r rs).Plays cap N 0 0) :
    (twoPiles m k r rs).tv N 0 0 ≤
      (planTV (far N m k) (l.map (phaseTV N m)) (l'.map fun r => (phaseTV N m r, phaseSlicedTV N m v r)) : ℚ) := by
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
    ((within_event E).comp (fixedCutDeck hm.le hk0 hk1))
    (Involutive.bijective (fixedCutDeck_involutive hm.le hk0 hk1)) (ideal_idem hs hm.le)
    (fun r _ _ hG σ => phase_sliced hs hm hk0 hk1 hG σ v0 v1 r) l l' (n := rs.length)
    (by simpa using (congrArg List.length split).symm) 1
  rw [avg_cut hm.le hk0 hk1 fun σ => if E (deck σ) then (1 : ℝ) else 0, avg_event, ← split]
    at near
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm.le, rounds_eq hm.le hk0 hk1 hs r rs (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  have len : l.length + l'.length - 1 = rs.length := by
    have := congrArg List.length split; simp at this; omega
  rw [planTV, List.length_map, List.length_map, List.map_map, len]
  change _ ≤ _
  simp only [Function.comp_def] at near ⊢
  linarith [(abs_le.mp near).1]

end Shufflemath.HumanTime
