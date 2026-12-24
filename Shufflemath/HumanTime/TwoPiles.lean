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

lemma ex_mono (p : Dist α) {g h : α → ℝ} (l : ∀ x, g x ≤ h x) : ex p g ≤ ex p h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (l x)
    (by exact_mod_cast Dist.mass_nonneg p x)

lemma ex_sub_const (p : Dist α) (g : α → ℝ) (c : ℝ) :
    ex p (fun x => g x - c) = ex p g - c := by
  have : ∑ x, (Dist.mass p x : ℝ) = 1 := by exact_mod_cast Dist.sum_mass p
  simp [ex, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, this]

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

lemma left_ge (hab : a ≠ b) (hm : m ≤ N) (h0m : 0 < m) (hs) (r : ℕ) (h0 : ∀ S, 0 ≤ f S)
    (h1 : ∀ S, f S ≤ 1) (σ : Deck N) :
    ex (pileIdealKernel N 2 (caps N m) hs 0 σ) (fun τ => f (halves hm a b τ)) -
        (rifflePassTV m r : ℚ) ≤
      Script.expect (List.replicate r (.riffle a)) f (halves hm a b σ) := by
  rw [ex_ideal]
  refine le_trans (le_of_eq ?_) (passes_ge a r h0 h1 (halves hm a b σ)
    (fun i : Fin m => (σ (Fin.castLE hm i) : ℕ))
    (by rw [halves, update_of_ne hab, onePile_same]) h0m)
  congr 2; funext q; congr 1
  rw [halves, halves, onePile, onePile, update_comm hab.symm, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact congrArg (fun x => (σ x : ℕ)) (embed_left hs q i hm)
  · congr 1; funext j
    exact congrArg (fun x => (σ x : ℕ)) (embed_left_right hs q j hm)

lemma right_ge (hm : m < N) (hs) (r : ℕ) (h0 : ∀ S, 0 ≤ f S)
    (h1 : ∀ S, f S ≤ 1) (σ : Deck N) :
    ex (pileIdealKernel N 2 (caps N m) hs 1 σ) (fun τ => f (halves hm.le a b τ)) -
        (rifflePassTV (N - m) r : ℚ) ≤
      Script.expect (List.replicate r (.riffle b)) f (halves hm.le a b σ) := by
  rw [ex_ideal]
  refine le_trans (le_of_eq ?_) (passes_ge b r h0 h1 (halves hm.le a b σ)
    (fun j : Fin (N - m) => (σ ⟨m + j, by omega⟩ : ℕ))
    (by rw [halves, update_self]) (by omega))
  congr 2; funext q; congr 1
  rw [halves, halves, update_idem]
  congr 1
  · congr 1; congr 1; funext i
    exact congrArg (fun x => (σ x : ℕ)) (embed_right_left hs q i hm.le)
  · congr 1; funext j
    exact congrArg (fun x => (σ x : ℕ)) (embed_right hs q j hm.le)

/-- Riffle both piles. -/
def phase (a b : ι) (r s : ℕ) : Script ι :=
  List.replicate r (.riffle a) ++ List.replicate s (.riffle b)

lemma phase_two_ge (hab : a ≠ b) (hm : m < N) (h0m : 0 < m) (hs) (r s : ℕ)
    (h0 : ∀ S, 0 ≤ f S) (h1 : ∀ S, f S ≤ 1) (σ : Deck N) :
    ex (pileIdealProtocol N 2 (caps N m) hs σ) (fun τ => f (halves hm.le a b τ)) -
        ((rifflePassTV m r + rifflePassTV (N - m) s : ℚ) : ℝ) ≤
      (phase a b r s).expect f (halves hm.le a b σ) := by
  have e : ex (pileIdealProtocol N 2 (caps N m) hs σ) (fun τ => f (halves hm.le a b τ)) =
      ex (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
        ex (pileIdealKernel N 2 (caps N m) hs 1 τ) fun υ => f (halves hm.le a b υ) := by
    change ex (FiniteKernel.comp _ (FiniteKernel.comp _ FiniteKernel.identity) σ) _ = _
    rw [FiniteKernel.comp_id_right, ex_comp]; rfl
  have mem := Script.expect_mem (List.replicate s (.riffle b)) h0 h1
  rw [e, phase, Script.expect_append]
  refine le_trans ?_ (left_ge hab hm.le h0m hs r (fun S => (mem S).1) (fun S => (mem S).2) σ)
  have := ex_mono (pileIdealKernel N 2 (caps N m) hs 0 σ) fun τ =>
    right_ge (a := a) (b := b) hm hs s h0 h1 τ
  rw [ex_sub_const] at this
  push_cast
  linarith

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

/-- `R` exchanges, a phase before each and after the last, and one stack. -/
def rounds (m k r s : ℕ) : ℕ → ι → ι → ι → ι → Script ι
  | 0, a, b, _, _ => phase a b r s ++ [.stack a b]
  | R + 1, a, b, c, d => phase a b r s ++ (exchange a b c d m k ++ rounds m k r s R a c b d)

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
    (r s R : ℕ) (h0 : ∀ S, 0 ≤ f S) (h1 : ∀ S, f S ≤ 1) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (σ : Deck N) :
    (idealRound hm.le hk0 hk1 hs)^[R] (fun σ => ex (pileIdealProtocol N 2 (caps N m) hs σ)
        fun τ => f (onePile a (deck τ))) σ -
        (((R + 1 : ℕ) * (rifflePassTV m r + rifflePassTV (N - m) s) : ℚ) : ℝ) ≤
      (rounds m k r s R a b c d).expect f (halves hm.le a b σ) := by
  induction R generalizing b c d σ with
  | zero =>
    have mem := Script.expect_mem [.stack a b] h0 h1
    rw [rounds, Script.expect_append]
    refine le_trans (le_of_eq ?_)
      (phase_two_ge hab hm h0m hs r s (fun S => (mem S).1) (fun S => (mem S).2) σ)
    simp only [iterate_zero, id, zero_add, Nat.cast_one, one_mul]
    congr 2; funext τ
    exact congrArg f (do_join hab hm.le τ).symm
  | succ R ih =>
    have mem := Script.expect_mem (exchange a b c d m k ++ rounds m k r s R a c b d) h0 h1
    rw [rounds, Script.expect_append]
    refine le_trans ?_
      (phase_two_ge hab hm h0m hs r s (fun S => (mem S).1) (fun S => (mem S).2) σ)
    have := ex_mono (pileIdealProtocol N 2 (caps N m) hs σ) fun τ =>
      ih hac hab had hbc.symm hcd hbd (fixedCutDeck hm.le hk0 hk1 τ)
    rw [ex_sub_const] at this
    simp only [Script.expect_append, do_exchange hab hac had hbc hbd hcd hm.le hk0 hk1]
    rw [iterate_succ_apply', idealRound]
    push_cast at this ⊢
    linarith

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

/-- Four slots: two piles and two places to put cut-off cards. -/
def twoPiles (m k r s R : ℕ) : Script (Fin 4) := .cut 0 1 m :: rounds m k r s R 0 1 2 3

theorem twoPiles_tv_le {cap r s R : ℕ} (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m)
    (hk1 : k ≤ N - m) (h : (twoPiles m k r s (R + 1)).Plays cap N 0 0) :
    (twoPiles m k r s (R + 1)).tv N 0 0 ≤ ((exchangeChainTV N m k (R + 1) +
      (R + 2 : ℕ) * (rifflePassTV m r + rifflePassTV (N - m) s) : ℚ) : ℝ) := by
  refine h.tv_le fun E _ => ?_
  have hE : ∀ S : Fin 4 → List ℕ, (0 : ℝ) ≤ (if E (S 0) then 1 else 0) ∧
      (if E (S 0) then 1 else 0) ≤ (1 : ℝ) := fun S => by split <;> norm_num
  have real := rounds_ge hm h0m hk0 hk1 (twoPilePartition_sum N m hm.le) r s (R + 1)
    (fun S => (hE S).1) (fun S => (hE S).2) (a := 0) (b := 1) (c := 2) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1
  rw [ideal_eq_run hm h0m h0k hk0 hk1] at real
  have ideal := ex_ge_avg (FiniteKernel.run (twoPileChainKernel N m k h0m hm h0k hk0 hk1) (R + 1)
    (Dist.pointMass (1 : Deck N))) (fun σ => (hE (onePile 0 (deck σ))).1)
    fun σ => (hE (onePile 0 (deck σ))).2
  rw [twoPileChain_run_pointMass_tv_eq_exchangeChainTV N m k h0m hm h0k hk0 hk1 (by omega)] at ideal
  simp only [onePile_same, avg, Finset.sum_boole] at ideal real
  change _ ≤ Script.expect _ _ (doCut 0 1 m (newDeck N 0))
  rw [do_split (by decide) hm.le]
  push_cast at real ideal ⊢
  linarith

end Shufflemath.HumanTime
