module

public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# Shuffling a deck by shuffling its halves

`Shuffles as A Z n e`: whatever else is on the table, `as a` shuffles the `n` cards in slot
`a ∈ A` to within `e` of uniform, using only the empty slots `Z`.  Riffles do this for one
pile (`passes_shuffles`).  If it can be done for piles of `m` and `N - m` cards, then
exchanging `k` cards between them and repeating does it for `N` cards
(`halving_shuffles`), so the construction can be nested for a deck of any size.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

variable {ι : Type*} [DecidableEq ι] {N m k n : ℕ}

/-- `as` rearranges the pile in slot `a` by the law `ν`; it needs the slots `Z` empty. -/
def Acts (as : Script ι) (a : ι) (Z : Finset ι) (ν : Dist (Perm (Fin n))) : Prop :=
  ∀ S : ι → List ℕ, (∀ z ∈ Z, S z = []) → ∀ (l : Fin n → ℕ) (f : (ι → List ℕ) → ℝ),
    as.expect f (update S a (List.ofFn l)) = ex ν fun q => f (update S a (List.ofFn (l ∘ q)))

/-- `ν` is within `e` of uniform. -/
def Near (ν : Dist (Perm (Fin n))) (e : ℚ) : Prop :=
  ∀ (G : Perm (Fin n) → ℝ) (w : ℝ), Within w G → |ex ν G - avg G| ≤ w * e

def Shuffles (as : ι → Script ι) (A Z : Finset ι) (n : ℕ) (e : ℚ) : Prop :=
  ∃ ν : Dist (Perm (Fin n)), (∀ a ∈ A, Acts (as a) a Z ν) ∧ Near ν e

lemma Near.of_one {ν : Dist (Perm (Fin n))} {e : ℚ}
    (h : ∀ G : Perm (Fin n) → ℝ, Within 1 G → |ex ν G - avg G| ≤ e) : Near ν e := by
  intro G w hG
  have scale : ∀ c : ℝ, ex ν (fun x => c * G x) - avg (fun x => c * G x) = c * (ex ν G - avg G) := by
    intro c
    simp only [ex, avg, mul_sub, Finset.mul_sum, mul_div_assoc', mul_left_comm]
  have pos : ∀ v : ℝ, 0 < v → Within v G → |ex ν G - avg G| ≤ v * e := by
    intro v hv ⟨lo, b⟩
    have := h (fun x => v⁻¹ * G x) ⟨v⁻¹ * lo, fun x => ⟨
      mul_le_mul_of_nonneg_left (b x).1 (inv_nonneg.mpr hv.le), by
      have := mul_le_mul_of_nonneg_left (b x).2 (inv_nonneg.mpr hv.le)
      rwa [mul_add, inv_mul_cancel₀ hv.ne'] at this⟩⟩
    rw [scale, abs_mul, abs_of_pos (inv_pos.mpr hv), inv_mul_le_iff₀ hv] at this
    exact this
  rcases hG.nonneg.eq_or_lt with z | hw
  · have e0 : (0 : ℝ) ≤ e := (abs_nonneg _).trans (h (fun _ => 0) ⟨0, fun _ => by norm_num⟩)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hd : 0 < δ / (e + 1) := by positivity
    obtain ⟨lo, b⟩ := hG
    refine (pos _ hd ⟨lo, fun x => ⟨(b x).1, (b x).2.trans (by linarith)⟩⟩).trans ?_
    rw [← z, zero_mul, zero_add, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · exact pos w hw hG

lemma Shuffles.mono {as : ι → Script ι} {A A' Z Z' : Finset ι} {e e' : ℚ} (h : Shuffles as A Z n e)
    (hA : A' ⊆ A) (hZ : Z ⊆ Z') (he : e ≤ e') : Shuffles as A' Z' n e' := by
  obtain ⟨ν, act, near⟩ := h
  exact ⟨ν, fun a ha S hS => act a (hA ha) S fun z hz => hS z (hZ hz), fun G w hG =>
    (near G w hG).trans (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr he) hG.nonneg)⟩

theorem Shuffles.tv_le [Fintype ι] {as : ι → Script ι} {A Z : Finset ι} {e : ℚ}
    (h : Shuffles as A Z n e) {a : ι} (ha : a ∈ A) {cap : ℕ} (p : (as a).Plays cap n a a) :
    (as a).tv n a a ≤ e := by
  obtain ⟨ν, act, near⟩ := h
  refine p.tv_le fun E _ => ?_
  have e0 : List.range n = List.ofFn fun i : Fin n => (i : ℕ) := by
    apply List.ext_getElem <;> simp
  rw [newDeck, e0]
  change _ ≤ (as a).expect _ (update _ a _)
  rw [act a ha _ fun _ _ => rfl]
  simp only [update_self]
  have b := near _ 1 (within_event E)
  rw [avg_event, one_mul] at b
  have := (abs_le.mp b).1
  change _ ≤ ex ν fun σ : Deck n => if E (deck σ) then (1 : ℝ) else 0
  linarith

/-- `r` riffles of one pile. -/
def riffles (r : ℕ) (a : ι) : Script ι := List.replicate r (.riffle a)

lemma acts_passes (a : ι) (Z : Finset ι) (s r : ℕ) :
    Acts (riffles r a) a Z (powConv (singleRiffleLaw s) r) := by
  intro S _ l f
  rw [riffles, expect_passes a r f _ l (update_self ..)]
  simp only [update_idem]

lemma near_passes {s : ℕ} (hs : 0 < s) (r : ℕ) :
    Near (powConv (singleRiffleLaw s) r) (rifflePassTV s r) := by
  intro G w hG
  rw [rifflePassTV_eq_tv _ hs r]
  exact abs_ex_sub_avg_le _ hG

lemma passes_shuffles (A Z : Finset ι) {s : ℕ} (hs : 0 < s) (r : ℕ) :
    Shuffles (riffles r) A Z s (rifflePassTV s r) :=
  ⟨_, fun a _ => acts_passes a Z s r, near_passes hs r⟩

/-! ### Two halves among other piles -/

/-- `S`, with the first `m` cards of `l` in slot `a` and the others in slot `b`. -/
def lay (S : ι → List ℕ) (a b : ι) (hm : m ≤ N) (l : Fin N → ℕ) : ι → List ℕ :=
  update (update S a (List.ofFn fun i : Fin m => l (Fin.castLE hm i))) b
    (List.ofFn fun j : Fin (N - m) => l ⟨m + j, by omega⟩)

variable {S : ι → List ℕ} {a b c d : ι}

lemma ofFn_halves (hm : m ≤ N) (l : Fin N → ℕ) : List.ofFn l =
    (List.ofFn fun i : Fin m => l (Fin.castLE hm i)) ++
      List.ofFn fun j : Fin (N - m) => l ⟨m + j, by omega⟩ := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
  split
  · rfl
  · congr 2; omega

lemma lay_join (hab : a ≠ b) (hb : S b = []) (hm : m ≤ N) (l : Fin N → ℕ) :
    doStack a b (lay S a b hm l) = update S a (List.ofFn l) := by
  rw [ofFn_halves hm l, lay]
  funext x
  simp only [doStack, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab]
  by_cases xb : x = b
  · subst xb; simp [xa, hb]
  · simp [xa, xb]

lemma lay_split (hab : a ≠ b) (hm : m ≤ N) (l : Fin N → ℕ) :
    doCut a b m (update S a (List.ofFn l)) = lay S a b hm l := by
  rw [ofFn_halves hm l, lay]
  funext x
  simp only [doCut, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab, List.take_left']
  by_cases xb : x = b
  · subst xb; simp [xa, List.drop_left']
  · simp [xa, xb]

lemma lay_exchange (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (hb : S b = []) (hc : S c = []) (hd : S d = []) (hm : m ≤ N) (hk0 : k ≤ m)
    (hk1 : k ≤ N - m) (l : Fin N → ℕ) (σ : Deck N) (f : (ι → List ℕ) → ℝ) :
    (exchange a b c d m k).expect f (lay S a b hm (l ∘ σ)) =
      f (lay S a c hm (l ∘ fixedCutDeck hm hk0 hk1 σ)) := by
  have app : ∀ x, fixedCutDeck hm hk0 hk1 σ x = σ (tpSwapCore N m k hm hk0 hk1 x) := fun _ => rfl
  have left : (List.ofFn fun i : Fin m => (l ∘ fixedCutDeck hm hk0 hk1 σ) (Fin.castLE hm i)) =
      (List.ofFn fun i : Fin m => (l ∘ σ) (Fin.castLE hm i)).take (m - k) ++
        (List.ofFn fun j : Fin (N - m) => (l ∘ σ) ⟨m + j, by omega⟩).take k := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_take, List.length_take,
      List.length_ofFn, comp_apply, app]
    split
    · rw [tpSwapCore_of_else _ _ _ _ _ _ (by simp; omega)]
    · rw [tpSwapCore_of_blockA _ _ _ _ _ _ (by simp; omega)]
      congr 3; simp; omega
  have right : (List.ofFn fun j : Fin (N - m) =>
        (l ∘ fixedCutDeck hm hk0 hk1 σ) ⟨m + j, by omega⟩) =
      (List.ofFn fun i : Fin m => (l ∘ σ) (Fin.castLE hm i)).drop (m - k) ++
        (List.ofFn fun j : Fin (N - m) => (l ∘ σ) ⟨m + j, by omega⟩).drop k := by
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_ofFn] at h1
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_drop, List.length_drop,
      List.length_ofFn, comp_apply, app]
    split
    · rw [tpSwapCore_of_blockB _ _ _ _ _ _ (by simp; omega)]
      congr 3; simp; omega
    · rw [tpSwapCore_of_else _ _ _ _ _ _ (by simp; omega)]
      congr 3; simp; omega
  change f _ = f _
  congr 1
  rw [lay, lay, left, right]
  funext x
  simp only [doStack, doCut, update_apply]
  by_cases xa : x = a
  · subst xa; simp [hab, hac, had, hab.symm, hbc]
  by_cases xb : x = b
  · subst xb; simp [xa, hbd, hbc, hb]
  by_cases xc : x = c
  · subst xc; simp [xa, xb, hab, hab.symm, hcd, had.symm, hbd.symm, hbc]
  by_cases xd : x = d
  · subst xd; simp [xa, xc, hd]
  · simp [xa, xb, xc, xd]

/-! ### The nested script -/

variable {ρ : Type*}

/-- Shuffle both halves, exchange `k` cards, shuffle both halves, ..., and stack them. -/
def halving (m k : ℕ) (X Y : ρ → ι → Script ι) (a : ι) : ρ → List ρ → ι → ι → ι → Script ι
  | r, [], b, _, _ => X r a ++ (Y r b ++ [.stack a b])
  | r, r' :: rs, b, c, d =>
    X r a ++ (Y r b ++ (exchange a b c d m k ++ halving m k X Y a r' rs c b d))

/-- Rearrange pile `i` by a random permutation. -/
noncomputable def pileMove (hs : ∑ i, caps N m i = N) (i : Fin 2) (ν : Dist (Perm (Fin (caps N m i)))) :
    FiniteKernel (Deck N) (Deck N) := fun σ => ν.map fun q => (embedOneDeck N 2 (caps N m) hs i q).trans σ

/-- Rearrange both piles. -/
noncomputable def bothMove (hs : ∑ i, caps N m i = N) (μ : Dist (Perm (Fin m)))
    (ν : Dist (Perm (Fin (N - m)))) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp (pileMove hs 0 μ) (pileMove hs 1 ν)

variable {Z : Finset ι} {μ : Dist (Perm (Fin m))} {ν : Dist (Perm (Fin (N - m)))}

lemma both_eq (hs : ∑ i, caps N m i = N) (hm : m ≤ N) (hab : a ≠ b) (ha : a ∉ Z) (hb : b ∉ Z)
    (hS : ∀ z ∈ Z, S z = []) {x y : Script ι} (hx : Acts x a Z μ) (hy : Acts y b Z ν)
    (l : Fin N → ℕ) (σ : Deck N) (f : (ι → List ℕ) → ℝ) :
    (x ++ y).expect f (lay S a b hm (l ∘ σ)) =
      ex (bothMove hs μ ν σ) fun τ => f (lay S a b hm (l ∘ τ)) := by
  rw [Script.expect_append, bothMove, ex_comp, pileMove, ex_map, lay, update_comm hab]
  rw [hx _ fun z hz => by rw [update_of_ne (ne_of_mem_of_not_mem hz hb)]; exact hS z hz]
  congr 1; funext q
  rw [pileMove, ex_map, update_comm hab.symm]
  have := hy (update S a (List.ofFn fun i : Fin m => l (σ (Fin.castLE hm (q i)))))
    (fun z hz => by rw [update_of_ne (ne_of_mem_of_not_mem hz ha)]; exact hS z hz)
    (fun j : Fin (N - m) => l (σ ⟨m + j, by omega⟩)) f
  refine this.trans ?_
  congr 1; funext q'
  congr 1
  rw [lay]
  congr 2
  · congr 1
    funext i
    simp only [comp_apply, trans_apply]
    rw [embed_right_left hs q' i hm, embed_left hs q i hm]
  · funext j
    simp only [comp_apply, trans_apply]
    rw [embed_right hs q' j hm, embed_left_right hs q _ hm]

/-- The laws of a plan. -/
noncomputable def planKernel (κ : Deck N → Deck N) (A : ρ → FiniteKernel (Deck N) (Deck N)) :
    List ρ → FiniteKernel (Deck N) (Deck N)
  | [] => FiniteKernel.identity
  | r :: l => FiniteKernel.comp (A r) fun y => planKernel κ A l (κ y)

lemma ex_planKernel (κ : Deck N → Deck N) (A : ρ → FiniteKernel (Deck N) (Deck N))
    (h : Deck N → ℝ) (l : List ρ) (σ : Deck N) : ex (planKernel κ A l σ) h = plan κ A h l σ := by
  induction l generalizing σ with
  | nil => exact ex_pointMass σ h
  | cons r l ih => rw [planKernel, ex_comp, plan]; congr 1; funext y; exact ih _

variable {A : Finset ι} {X Y : ρ → ι → Script ι} {μ : ρ → Dist (Perm (Fin m))}
  {ν : ρ → Dist (Perm (Fin (N - m)))}

lemma halving_eq (hs : ∑ i, caps N m i = N) (hm : m ≤ N) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : a ∉ Z) (hbZ : b ∉ Z) (hcZ : c ∉ Z)
    (hS : ∀ z ∈ Z, S z = []) (hb : S b = []) (hc : S c = []) (hd : S d = [])
    (hX : ∀ r, Acts (X r a) a Z (μ r)) (hY : ∀ r, Acts (Y r b) b Z (ν r) ∧ Acts (Y r c) c Z (ν r))
    (l : Fin N → ℕ) (f : (ι → List ℕ) → ℝ) (r : ρ) (rs : List ρ) (σ : Deck N) :
    (halving m k X Y a r rs b c d).expect f (lay S a b hm (l ∘ σ)) =
      plan (fixedCutDeck hm hk0 hk1) (fun r => bothMove hs (μ r) (ν r))
        (fun τ => f (update S a (List.ofFn (l ∘ fixedCutDeck hm hk0 hk1 τ)))) (r :: rs) σ := by
  induction rs generalizing r b c σ with
  | nil =>
    rw [halving, ← List.append_assoc, Script.expect_append,
      both_eq hs hm hab ha hbZ hS (hX r) (hY r).1, plan]
    congr 1; funext τ
    rw [plan, fixedCutDeck_involutive]
    exact congrArg f (lay_join hab hb hm _)
  | cons r' rs ih =>
    rw [halving, ← List.append_assoc, Script.expect_append,
      both_eq hs hm hab ha hbZ hS (hX r) (hY r).1, plan]
    congr 1; funext τ
    rw [Script.expect_append, lay_exchange hab hac had hbc hbd hcd hb hc hd hm hk0 hk1]
    exact ih hac hab hbc.symm hcd hbd hcZ hbZ hc hb (fun r => (hY r).symm) r' _

/-- The whole script for the pile in slot `a`. -/
def halved (m k : ℕ) (X Y : ρ → ι → Script ι) (r : ρ) (rs : List ρ) (b c d a : ι) : Script ι :=
  .cut a b m :: halving m k X Y a r rs b c d

lemma both_near (hs : ∑ i, caps N m i = N) {μ : Dist (Perm (Fin m))} {ν : Dist (Perm (Fin (N - m)))}
    {x y : ℚ} (hμ : Near μ x) (hν : Near ν y) (G : Deck N → ℝ) (w : ℝ) (hG : Within w G)
    (σ : Deck N) : |ex (bothMove hs μ ν σ) G - ex (pileIdealProtocol N 2 (caps N m) hs σ) G| ≤
      w * (x + y : ℚ) := by
  have one : ∀ (F : Deck N → ℝ), Within w F → ∀ τ,
      |ex (pileMove hs 0 μ τ) F - ex (pileIdealKernel N 2 (caps N m) hs 0 τ) F| ≤ w * x := by
    intro F hF τ
    rw [pileMove, ex_map, ex_ideal]; exact hμ _ w (hF.comp _)
  have two : ∀ (F : Deck N → ℝ), Within w F → ∀ τ,
      |ex (pileMove hs 1 ν τ) F - ex (pileIdealKernel N 2 (caps N m) hs 1 τ) F| ≤ w * y := by
    intro F hF τ
    rw [pileMove, ex_map, ex_ideal]; exact hν _ w (hF.comp _)
  rw [bothMove, ex_comp, ex_protocol]
  have p := abs_ex_sub_le (pileMove hs 0 μ σ) (two G hG)
  have q := one _ (hG.ex (pileIdealKernel N 2 (caps N m) hs 1)) σ
  push_cast
  exact (abs_sub_le _ _ _).trans ((add_le_add p q).trans (le_of_eq (by ring)))

/-- The core, with separate errors `e'` for phases behind an ideal round. -/
theorem halved_core (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hZ : b ∉ Z ∧ c ∉ Z) (hA : ∀ a ∈ A, a ∉ {b, c, d} ∪ Z)
    (hX : ∀ r, ∀ a ∈ A, Acts (X r a) a Z (μ r))
    (hY : ∀ r, Acts (Y r b) b Z (ν r) ∧ Acts (Y r c) c Z (ν r)) {x y e' : ρ → ℚ}
    (hμ : ∀ r, Near (μ r) (x r)) (hν : ∀ r, Near (ν r) (y r))
    (he' : ∀ r (G : Deck N → ℝ) (w : ℝ), Within w G → ∀ σ,
      |idealStep (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le))
        (fixedCutDeck hm.le hk0 hk1) (fun τ =>
          ex (bothMove (twoPilePartition_sum N m hm.le) (μ r) (ν r) τ) G -
          ex (pileIdealProtocol N 2 (caps N m) (twoPilePartition_sum N m hm.le) τ) G) σ| ≤ w * e' r)
    {r : ρ} {rs : List ρ} (l l' : List ρ) (split : r :: rs = l ++ l') :
    Shuffles (halved m k X Y r rs b c d) A ({b, c, d} ∪ Z) N
      (planTV (far N m k) (l.map fun r => x r + y r) (l'.map fun r => (x r + y r, e' r))) := by
  have hs := twoPilePartition_sum N m hm.le
  set κ := fixedCutDeck hm.le hk0 hk1
  set B : ρ → FiniteKernel (Deck N) (Deck N) := fun r => bothMove hs (μ r) (ν r)
  refine ⟨(planKernel κ B (r :: rs) 1).map κ, fun a ha S hS u f => ?_, .of_one fun G hG => ?_⟩
  · have out := hA a ha
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at out
    obtain ⟨⟨hab, hac, had⟩, haZ⟩ := out
    rw [ex_map, ex_planKernel]
    change Script.expect _ f (doCut a b m _) = _
    rw [lay_split hab hm.le]
    exact halving_eq hs hm.le hk0 hk1 hab hac had hbc hbd hcd haZ hZ.1 hZ.2
      (fun z hz => hS z (by simp [hz])) (hS b (by simp)) (hS c (by simp)) (hS d (by simp))
      (fun r => hX r a ha) hY u f r rs 1
  · rw [ex_map, ex_planKernel, ← avg_cut hm.le hk0 hk1 G, split]
    have len : l.length + l'.length = rs.length + 1 := by
      simpa using (congrArg List.length split).symm
    have near := plan_near (P := pileIdealProtocol N 2 (caps N m) hs) (κ := κ) (A := B)
      (e := fun r => x r + y r) (h := fun τ => G (κ τ))
      (fun r G => by
        simp only [B, bothMove, ex_comp, pileMove, ex_map]
        exact (avg_act (μ r) _ fun σ => ex (ν r) fun q =>
          G ((embedOneDeck N 2 (caps N m) hs 1 q).trans σ)).trans (avg_act (ν r) _ G))
      (fun G => by simp only [ex_protocol]; exact (avg_ideal hs 0 _).trans (avg_ideal hs 1 G))
      (fun r => both_near hs (hμ r) (hν r)) (ideal_near hm h0m h0k hk0 hk1) (hG.comp κ)
      (Involutive.bijective (fixedCutDeck_involutive hm.le hk0 hk1)) (ideal_idem hs hm.le) he' l l'
      len 1
    rw [planTV, List.length_map, List.length_map, List.map_map, len, Nat.add_sub_cancel]
    exact near

/-- Shuffling the halves of a pile, again and again, shuffles the pile. -/
theorem halving_shuffles (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hZ : b ∉ Z ∧ c ∉ Z) (hA : ∀ a ∈ A, a ∉ {b, c, d} ∪ Z)
    {x y : ρ → ℚ} (hX : ∀ r, Shuffles (X r) A Z m (x r))
    (hY : ∀ r, Shuffles (Y r) {b, c} Z (N - m) (y r)) {r : ρ} {rs : List ρ} (l l' : List ρ)
    (split : r :: rs = l ++ l') : Shuffles (halved m k X Y r rs b c d) A ({b, c, d} ∪ Z) N
      (planTV (far N m k) (l.map fun r => x r + y r)
        (l'.map fun r => (x r + y r, x r + y r))) := by
  choose μ aμ nμ using hX
  choose ν aν nν using hY
  exact halved_core hm h0m h0k hk0 hk1 hbc hbd hcd hZ hA aμ
    (fun r => ⟨aν r b (by simp), aν r c (by simp)⟩) nμ nν
    (fun r G w hG σ => abs_ex_le _ fun _ => both_near _ (nμ r) (nν r) G w hG _) l l' split

/-- The innermost level: both halves are riffled, `r.1` and `r.2` times. -/
theorem riffled_halves (hm : m < N) (h0m : 0 < m) (h0k : 0 < k) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hA : ∀ a ∈ A, a ∉ {b, c, d} ∪ (∅ : Finset ι))
    {v : ℚ} (v0 : Junction (m - k) k v) (v1 : Junction k (N - m - k) v) {r : ℕ × ℕ}
    {rs : List (ℕ × ℕ)} (l l' : List (ℕ × ℕ)) (split : r :: rs = l ++ l') :
    Shuffles (halved m k (fun r => riffles r.1) (fun r => riffles r.2) r rs b c d) A
      ({b, c, d} ∪ ∅) N (planTV (far N m k)
        (l.map fun r => rifflePassTV m r.1 + rifflePassTV (N - m) r.2)
        (l'.map fun r => (rifflePassTV m r.1 + rifflePassTV (N - m) r.2, phaseSlicedTV N m v r))) := by
  have sliced := fun (r : ℕ × ℕ) (G : Deck N → ℝ) (w : ℝ) (hG : Within w G) (σ : Deck N) =>
    phase_sliced (twoPilePartition_sum N m hm.le) hm hk0 hk1 hG σ v0 v1 r
  have x := fun (r : ℕ × ℕ) (a : ι) (_ : a ∈ A) => acts_passes a ∅ m r.1
  have y := fun r : ℕ × ℕ => And.intro (acts_passes b ∅ (N - m) r.2) (acts_passes c ∅ (N - m) r.2)
  have z := fun r : ℕ × ℕ => near_passes h0m r.1
  have w := fun r : ℕ × ℕ => near_passes (show 0 < N - m by omega) r.2
  exact halved_core hm h0m h0k hk0 hk1 hbc hbd hcd (by simp) hA x y z w sliced l l' split

end Shufflemath.HumanTime
