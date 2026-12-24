module

public import Shufflemath.HumanTime.TwoPiles

@[expose] public section

/-!
# A deck in any number of piles

`laid` puts a deck into piles of sizes `n`, one per slot.  Cuts and stacks only move
positions, so a route is run once, on the positions themselves (`move`, a computation), and
then acts on every deck by one fixed permutation (`expect_still`).  `deal_eq` turns the whole
script into a plan in the sense of `plan_near`, and `deal_tv_le` bounds its distance from
uniform by that of the ideal chain.
-/

namespace Shufflemath.HumanTime

open Function Equiv FiniteDeck

variable {ι α β : Type*} [DecidableEq ι]

/-! ### Cuts and stacks move positions -/

/-- What cuts and stacks do; riffles are skipped. -/
def Script.move : Script ι → (ι → List α) → ι → List α
  | [], S => S
  | .riffle _ :: as, S => move as S
  | .cut i j k :: as, S => move as (doCut i j k S)
  | .stack i j :: as, S => move as (doStack i j S)

/-- No riffles. -/
def Script.Still : Script ι → Prop
  | [] => True
  | .riffle _ :: _ => False
  | .cut _ _ _ :: as => Still as
  | .stack _ _ :: as => Still as

instance Script.decidableStill : ∀ as : Script ι, Decidable as.Still
  | [] => inferInstanceAs (Decidable True)
  | .riffle _ :: _ => inferInstanceAs (Decidable False)
  | .cut _ _ _ :: as => decidableStill as
  | .stack _ _ :: as => decidableStill as

lemma doCut_map (g : α → β) (i j : ι) (k : ℕ) (S : ι → List α) :
    doCut i j k (fun x => (S x).map g) = fun x => (doCut i j k S x).map g := by
  funext x; simp only [doCut, update_apply]; split_ifs <;> simp

lemma doStack_map (g : α → β) (i j : ι) (S : ι → List α) :
    doStack i j (fun x => (S x).map g) = fun x => (doStack i j S x).map g := by
  funext x; simp only [doStack, update_apply]; split_ifs <;> simp

lemma Script.move_map (g : α → β) (as : Script ι) (S : ι → List α) :
    as.move (fun x => (S x).map g) = fun x => (as.move S x).map g := by
  induction as generalizing S with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp only [Script.move, doCut_map, doStack_map, ih]

lemma Script.expect_still {as : Script ι} (h : as.Still) (f : (ι → List ℕ) → ℝ)
    (S : ι → List ℕ) : as.expect f S = f (as.move S) := by
  induction as generalizing S with
  | nil => rfl
  | cons a as ih => cases a <;> first | exact h.elim | exact ih h _

/-! ### Piles in slots -/

/-- Slot `x` holds pile `who x`, whose positions carry the labels `f`. -/
def laid {p : ℕ} (n : Fin p → ℕ) (who : ι → Option (Fin p)) (f : ℕ → α) (x : ι) : List α :=
  match who x with
  | some u => (List.range (n u)).map fun j => f (prefixCap p n u + j)
  | none => []

omit [DecidableEq ι] in
lemma laid_map {p : ℕ} (n : Fin p → ℕ) (who : ι → Option (Fin p)) (g : α → β) (f : ℕ → α) :
    (fun x => (laid n who f x).map g) = laid n who (g ∘ f) := by
  funext x; unfold laid; split <;> simp

/-- The card at position `i`. -/
def card {N : ℕ} (σ : Deck N) (i : ℕ) : ℕ := if h : i < N then σ ⟨i, h⟩ else 0

lemma card_mul {N : ℕ} (σ K : Deck N) (i : ℕ) (h : i < N) : card σ (card K i) = card (σ * K) i := by
  simp [card, h]

lemma deck_eq_map {N : ℕ} (σ : Deck N) : deck σ = (List.range N).map (card σ) := by
  apply List.ext_getElem (by simp [deck])
  intro i h1 h2
  simp only [deck, List.length_ofFn] at h1
  simp [deck, card, h1]

variable {N p : ℕ} {n : Fin p → ℕ} (hs : ∑ i, n i = N) {who : ι → Option (Fin p)} {slot : Fin p → ι}

/-- Slot `slot u` holds pile `u`, and no other slot does. -/
def Holds (who : ι → Option (Fin p)) (slot : Fin p → ι) : Prop := ∀ x u, who x = some u ↔ x = slot u

include hs in
lemma pos_lt (u : Fin p) (j : Fin (n u)) : prefixCap p n u + j < N :=
  (blockEnumeration N p n hs u j).val.isLt

/-- Position `j` of pile `u`. -/
def posn (u : Fin p) (j : Fin (n u)) : Fin N := ⟨prefixCap p n u + j, pos_lt hs u j⟩

lemma embed_same (u : Fin p) (q : Perm (Fin (n u))) (j : Fin (n u)) :
    embedOneDeck N p n hs u q (posn hs u j) = posn hs u (q j) :=
  embedOneDeck_eval_subtype N p n hs u q j

lemma embed_other {u v : Fin p} (h : v ≠ u) (q : Perm (Fin (n u))) (j : Fin (n v)) :
    embedOneDeck N p n hs u q (posn hs v j) = posn hs v j :=
  embedOneDeck_not_block N p n hs u q _ v h (blockEnumeration N p n hs v j).property

lemma exists_posn (x : Fin N) : ∃ u j, x = posn hs u j := by
  obtain ⟨u, hx⟩ := (blockIsPartition N p n hs).1 x
  refine ⟨u, (blockEnumeration N p n hs u).symm ⟨x, hx⟩, ?_⟩
  exact (congrArg Subtype.val ((blockEnumeration N p n hs u).apply_symm_apply ⟨x, hx⟩)).symm

omit [DecidableEq ι] in
lemma laid_card (σ : Deck N) (u : Fin p) (hold : Holds who slot) :
    laid n who (card σ) (slot u) = List.ofFn fun j : Fin (n u) => (σ (posn hs u j) : ℕ) := by
  have : who (slot u) = some u := (hold _ _).mpr rfl
  simp only [laid, this]
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp [card, posn, pos_lt hs u ⟨j, h1⟩]

/-! ### Phases -/

/-- `r` passes over pile `u`, as a move on decks. -/
noncomputable def pilePasses (u : Fin p) (r : ℕ) : FiniteKernel (Deck N) (Deck N) := fun σ =>
  (powConv (singleRiffleLaw (n u)) r).map fun q => (embedOneDeck N p n hs u q).trans σ

lemma expect_pile {f : (ι → List ℕ) → ℝ} (hold : Holds who slot) (u : Fin p) (r : ℕ) (σ : Deck N) :
    Script.expect (List.replicate r (.riffle (slot u))) f (laid n who (card σ)) =
      ex (pilePasses hs u r σ) fun τ => f (laid n who (card τ)) := by
  rw [expect_passes (slot u) r f _ _ (laid_card hs σ u hold), pilePasses, ex_map]
  congr 1; funext q; congr 1; funext x
  by_cases h : x = slot u
  · subst h
    rw [update_self, laid_card hs _ u hold]
    congr 1; funext j
    exact congrArg (fun y => (σ y : ℕ)) (embed_same hs u q j).symm
  · rw [update_of_ne h]
    cases e : who x with
    | none => simp only [laid, e]
    | some v =>
      have xv := (hold x v).mp e
      subst xv
      have vu : v ≠ u := fun c => h (by rw [c])
      rw [laid_card hs _ v hold, laid_card hs _ v hold]
      congr 1; funext j
      exact congrArg (fun y => (σ y : ℕ)) (embed_other hs vu q j).symm

/-- One kernel per pile, in turn. -/
noncomputable def sweep (K : Fin p → FiniteKernel (Deck N) (Deck N)) :
    List (Fin p) → FiniteKernel (Deck N) (Deck N)
  | [] => FiniteKernel.identity
  | u :: us => FiniteKernel.comp (K u) (sweep K us)

/-- Riffle every pile `u` in `us`, `r u` times. -/
def sweepScript (slot : Fin p → ι) (r : Fin p → ℕ) (us : List (Fin p)) : Script ι :=
  us.flatMap fun u => List.replicate (r u) (.riffle (slot u))

lemma expect_sweep {f : (ι → List ℕ) → ℝ} (hold : Holds who slot) (r : Fin p → ℕ)
    (us : List (Fin p)) (σ : Deck N) :
    (sweepScript slot r us).expect f (laid n who (card σ)) =
      ex (sweep (fun u => pilePasses hs u (r u)) us σ) fun τ => f (laid n who (card τ)) := by
  induction us generalizing σ with
  | nil =>
    change _ = ex (Dist.pointMass σ) _
    rw [ex_pointMass]; rfl
  | cons u us ih =>
    rw [sweepScript, List.flatMap_cons, Script.expect_append, expect_pile hs hold, sweep, ex_comp]
    congr 1; funext τ; exact ih τ

/-- Make every pile uniform. -/
noncomputable def ideal : FiniteKernel (Deck N) (Deck N) :=
  sweep (pileIdealKernel N p n hs) (List.finRange p)

lemma ex_ideal_pile (u : Fin p) (σ : Deck N) (G : Deck N → ℝ) :
    ex (pileIdealKernel N p n hs u σ) G = avg fun q => G (σ * embedOneDeck N p n hs u q) :=
  ex_ideal hs u σ G

lemma pile_near (u : Fin p) (hu : 0 < n u) (r : ℕ) {G : Deck N → ℝ} {w : ℝ} (hG : Within w G)
    (σ : Deck N) : |ex (pilePasses hs u r σ) G - ex (pileIdealKernel N p n hs u σ) G| ≤
      w * (rifflePassTV (n u) r : ℚ) := by
  rw [pilePasses, ex_map, ex_ideal, rifflePassTV_eq_tv _ hu r]
  exact abs_ex_sub_avg_le _ (hG.comp _)

lemma sweep_near {K L : Fin p → FiniteKernel (Deck N) (Deck N)} {e : Fin p → ℚ}
    (h : ∀ u (G : Deck N → ℝ) (w : ℝ), Within w G → ∀ σ, |ex (K u σ) G - ex (L u σ) G| ≤ w * e u)
    (us : List (Fin p)) {G : Deck N → ℝ} {w : ℝ} (hG : Within w G) (σ : Deck N) :
    |ex (sweep K us σ) G - ex (sweep L us σ) G| ≤ w * ((us.map e).sum : ℚ) := by
  induction us generalizing σ with
  | nil => simp [sweep]
  | cons u us ih =>
    simp only [sweep, ex_comp, List.map_cons, List.sum_cons]
    have a := abs_ex_sub_le (K u σ) fun y => ih y
    have b := h u _ w (hG.ex (sweep L us)) σ
    rw [Rat.cast_add]
    linarith [abs_sub_le (ex (K u σ) fun y => ex (sweep K us y) G)
      (ex (K u σ) fun y => ex (sweep L us y) G) (ex (L u σ) fun y => ex (sweep L us y) G)]

lemma avg_sweep {K : Fin p → FiniteKernel (Deck N) (Deck N)}
    (h : ∀ u (G : Deck N → ℝ), avg (fun σ => ex (K u σ) G) = avg G) (us : List (Fin p))
    (G : Deck N → ℝ) : avg (fun σ => ex (sweep K us σ) G) = avg G := by
  induction us with
  | nil => exact congrArg avg (funext fun σ => ex_pointMass σ G)
  | cons u us ih => simp only [sweep, ex_comp]; rw [h, ih]

/-! ### Making piles uniform twice changes nothing -/

/-- Average over all orders of pile `u`. -/
noncomputable def even (u : Fin p) (G : Deck N → ℝ) (σ : Deck N) : ℝ :=
  avg fun q => G (σ * embedOneDeck N p n hs u q)

lemma embed_commute {u v : Fin p} (h : u ≠ v) (q : Perm (Fin (n u))) (q' : Perm (Fin (n v))) :
    embedOneDeck N p n hs u q * embedOneDeck N p n hs v q' =
      embedOneDeck N p n hs v q' * embedOneDeck N p n hs u q := by
  ext x
  obtain ⟨w, j, rfl⟩ := exists_posn hs x
  rw [Perm.mul_apply, Perm.mul_apply]
  by_cases a : w = u
  · subst a; rw [embed_other hs h, embed_same, embed_other hs h]
  · by_cases b : w = v
    · subst b; rw [embed_same, embed_other hs a, embed_other hs a, embed_same]
    · rw [embed_other hs b, embed_other hs a, embed_other hs b]

lemma even_idem (u : Fin p) (G : Deck N → ℝ) : even hs u (even hs u G) = even hs u G := by
  funext σ
  refine (congrArg avg (funext fun q => ?_)).trans (avg_same _)
  refine Eq.trans (congrArg avg (funext fun q' => ?_)) (avg_mul_left q _)
  rw [mul_assoc, ← embedOneDeck_mul]

lemma even_commute (u v : Fin p) (G : Deck N → ℝ) :
    even hs u (even hs v G) = even hs v (even hs u G) := by
  by_cases h : u = v
  · rw [h]
  funext σ
  simp only [even]
  rw [avg_comm]
  refine congrArg avg (funext fun q' => congrArg avg (funext fun q => ?_))
  rw [mul_assoc, embed_commute hs h, mul_assoc]

lemma ex_sweep_ideal (us : List (Fin p)) (G : Deck N → ℝ) :
    (fun σ => ex (sweep (pileIdealKernel N p n hs) us σ) G) =
      us.foldr (fun u F => even hs u F) G := by
  induction us with
  | nil => exact funext fun σ => ex_pointMass σ G
  | cons u us ih =>
    funext σ
    rw [sweep, ex_comp, ih]
    exact ex_ideal_pile hs u σ _

lemma even_foldr (u : Fin p) (us : List (Fin p)) (G : Deck N → ℝ) :
    even hs u (us.foldr (fun u F => even hs u F) G) =
      us.foldr (fun u F => even hs u F) (even hs u G) := by
  induction us with
  | nil => rfl
  | cons v us ih => rw [List.foldr_cons, even_commute, ih, List.foldr_cons]

lemma foldr_idem (us : List (Fin p)) (G : Deck N → ℝ) :
    us.foldr (fun u F => even hs u F) (us.foldr (fun u F => even hs u F) G) =
      us.foldr (fun u F => even hs u F) G := by
  induction us generalizing G with
  | nil => rfl
  | cons u us ih =>
    simp only [List.foldr_cons]
    rw [← even_foldr, even_idem, ih]

lemma ideal_twice (G : Deck N → ℝ) (σ : Deck N) :
    ex (ideal hs σ) (fun y => ex (ideal hs y) G) = ex (ideal hs σ) G := by
  have e := ex_sweep_ideal hs (List.finRange p)
  have := congrFun ((e _).trans (foldr_idem hs _ G)) σ
  rw [← e G] at this
  exact this

/-! ### The whole script -/

/-- Phases `r`, `rs`, with `route` in between and `finish` at the end. -/
def deals (slot : Fin p → ι) (route finish : Script ι) :
    (Fin p → ℕ) → List (Fin p → ℕ) → Script ι
  | r, [] => sweepScript slot r (List.finRange p) ++ finish
  | r, r' :: rs => sweepScript slot r (List.finRange p) ++ (route ++ deals slot route finish r' rs)

/-- `start`, `route` and `finish` do with positions what they should: `route` moves the card
at position `K i` to position `i`. -/
structure Deals (N : ℕ) (n : Fin p → ℕ) (who : ι → Option (Fin p)) (slot : Fin p → ι)
    (a b : ι) (start route finish : Script ι) (K : Deck N) : Prop where
  holds : Holds who slot
  still : start.Still ∧ route.Still ∧ finish.Still
  start_eq : start.move (newDeck N a) = laid n who id
  route_eq : route.move (laid n who id) = laid n who (card K)
  finish_eq : finish.move (laid n who id) = onePile b (List.range N)

variable {a b : ι} {start route finish : Script ι} {K : Deck N}

omit [DecidableEq ι] in
lemma laid_congr {f g : ℕ → α} (hs : ∑ i, n i = N) (h : ∀ i < N, f i = g i) :
    laid n who f = laid n who g := by
  funext x; unfold laid
  split
  · rename_i u _
    exact List.map_congr_left fun j hj => h _ (pos_lt hs u ⟨j, List.mem_range.mp hj⟩)
  · rfl

include hs in
lemma Deals.route_deck (D : Deals N n who slot a b start route finish K) (σ : Deck N) :
    route.move (laid n who (card σ)) = laid n who (card (σ * K)) := by
  have := route.move_map (card σ) (laid n who id)
  rw [laid_map, D.route_eq, laid_map] at this
  exact this.trans (laid_congr hs fun i h => card_mul σ K i h)

lemma Deals.finish_deck (D : Deals N n who slot a b start route finish K) (σ : Deck N) :
    finish.move (laid n who (card σ)) = onePile b (deck σ) := by
  have := finish.move_map (card σ) (laid n who id)
  rw [laid_map, D.finish_eq] at this
  refine this.trans (funext fun x => ?_)
  by_cases h : x = b
  · subst h; rw [onePile_same, onePile_same, deck_eq_map]
  · simp [onePile, h]

/-- Exchange positions by `K`. -/
def shift (K : Deck N) (σ : Deck N) : Deck N := σ * K

theorem Deals.eq_plan (D : Deals N n who slot a b start route finish K) {f : (ι → List ℕ) → ℝ}
    (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) (σ : Deck N) :
    (deals slot route finish r rs).expect f (laid n who (card σ)) =
      plan (shift K) (fun r => sweep (fun u => pilePasses hs u (r u)) (List.finRange p))
        (fun τ => f (onePile b (deck (τ * K⁻¹)))) (r :: rs) σ := by
  induction rs generalizing r σ with
  | nil =>
    rw [deals, Script.expect_append, expect_sweep hs D.holds, plan]
    congr 1; funext τ
    rw [Script.expect_still D.still.2.2, D.finish_deck, plan, shift, mul_inv_cancel_right]
  | cons r' rs ih =>
    rw [deals, Script.expect_append, expect_sweep hs D.holds, plan]
    congr 1; funext τ
    rw [Script.expect_append, Script.expect_still D.still.2.1, D.route_deck hs]
    exact ih r' _

/-- Errors of one phase, added up. -/
def sweepTV (n r : Fin p → ℕ) : ℚ := ((List.finRange p).map fun u => rifflePassTV (n u) (r u)).sum

/-- The phases `r`, as one kernel. -/
noncomputable def phases (r : Fin p → ℕ) : FiniteKernel (Deck N) (Deck N) :=
  sweep (fun u => pilePasses hs u (r u)) (List.finRange p)

lemma phases_near (hn : ∀ u, 0 < n u) (r : Fin p → ℕ) (G : Deck N → ℝ) (w : ℝ) (hG : Within w G)
    (σ : Deck N) : |ex (phases hs r σ) G - ex (ideal hs σ) G| ≤ w * (sweepTV n r : ℚ) :=
  sweep_near (fun u _ _ hG σ => pile_near hs u (hn u) (r u) hG σ) _ hG σ

lemma avg_phases (r : Fin p → ℕ) (G : Deck N → ℝ) :
    avg (fun σ => ex (phases hs r σ) G) = avg G :=
  avg_sweep (fun u G => by simp only [pilePasses, ex_map]; exact avg_act _ _ G) _ G

lemma avg_ideal_piles (G : Deck N → ℝ) : avg (fun σ => ex (ideal hs σ) G) = avg G :=
  avg_sweep (fun u G => by
    simp only [ex_ideal_pile]
    rw [avg_comm]
    exact (congrArg avg (funext fun q => avg_shift _ G)).trans (avg_same _)) _ G

/-- The ideal chain is within `q k` of uniform after `k` routes. -/
def Mixes (K : Deck N) (q : ℕ → ℚ) : Prop := ∀ k (G : Deck N → ℝ) (w : ℝ), Within w G → ∀ σ,
  |(idealStep (ideal hs) (shift K))^[k + 1] G σ - avg G| ≤ w * q k

/-- `e' r` bounds the error of the phase `r` behind an ideal phase and the route. -/
def Behind (K : Deck N) (e' : (Fin p → ℕ) → ℚ) : Prop := ∀ r (G : Deck N → ℝ) (w : ℝ),
  Within w G → ∀ σ, |idealStep (ideal hs) (shift K)
    (fun y => ex (phases hs r y) G - ex (ideal hs y) G) σ| ≤ w * e' r

lemma piles_near (hn : ∀ u, 0 < n u) {q : ℕ → ℚ} (hq : Mixes hs K q) {e' : (Fin p → ℕ) → ℚ}
    (he : Behind hs K e') {h : Deck N → ℝ}
    (hh : Within 1 h) (l l' : List (Fin p → ℕ)) {m : ℕ} (hm : l.length + l'.length = m + 1)
    (σ : Deck N) : |plan (shift K) (phases hs) h (l ++ l') σ - avg h| ≤
      ((q m + early q l'.length (l'.map (sweepTV n)).sum (l.map (sweepTV n)) +
        late q l.length (l'.map fun r => (sweepTV n r, e' r)) : ℚ) : ℝ) :=
  plan_near (avg_phases hs) (avg_ideal_piles hs) (phases_near hs hn) hq hh
    (Equiv.mulRight K).bijective (ideal_twice hs) he l l' hm σ

/-- If the ideal chain mixes at rate `q`, the script is within `planTV q` of uniform. -/
theorem Deals.tv_le [Fintype ι] {cap : ℕ} (D : Deals N n who slot a b start route finish K)
    (hn : ∀ u, 0 < n u) {q : ℕ → ℚ} (hq : Mixes hs K q) {e' : (Fin p → ℕ) → ℚ}
    (he : Behind hs K e') {r : Fin p → ℕ} {rs : List (Fin p → ℕ)}
    (l l' : List (Fin p → ℕ)) (split : r :: rs = l ++ l')
    (h : (start ++ deals slot route finish r rs).Plays cap N a b) :
    (start ++ deals slot route finish r rs).tv N a b ≤
      (planTV q (l.map (sweepTV n)) (l'.map fun r => (sweepTV n r, e' r)) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have len : l.length + l'.length = rs.length + 1 := by
    simpa using (congrArg List.length split).symm
  have near := piles_near hs hn hq he ((within_event E).comp fun τ => τ * K⁻¹) l l' len 1
  rw [avg_shift K⁻¹ fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0, avg_event, ← split] at near
  rw [Script.expect_append, Script.expect_still D.still.1, D.start_eq,
    laid_congr (g := card (1 : Deck N)) hs (fun i h => by simp [card, h]), D.eq_plan hs]
  rw [planTV, List.length_map, List.length_map, List.map_map, len, Nat.add_sub_cancel]
  simp only [onePile_same]
  have := (abs_le.mp near).1
  simp only [Function.comp_def]
  unfold phases at this
  linarith

/-! ### Routes given by a table -/

section Tables

variable (p)

/-- Slots `0, …, p - 1` hold the piles; slot `p + i (p - 1) + e` holds slice `e + 1` of pile `i`. -/
def slice (i e : ℕ) : ℕ := if e = 0 then i else p + i * (p - 1) + (e - 1)

/-- Cut every pile `i` into slices of `T i i, T i (i + 1), …` cards (mod `p`), then stack the
slices meant for pile `j` under the one that is there, in the order `j`, `j + 1`, … of the piles
they come from.  For a symmetric `T` the route then undoes itself. -/
def tableRoute (T : ℕ → ℕ → ℕ) : List (Action ℕ) :=
  ((List.range p).flatMap fun i => (List.range (p - 1)).map fun e =>
    .cut (slice p i e) (slice p i (e + 1)) (T i ((i + e) % p))) ++
  (List.range p).flatMap fun j => (List.range (p - 1)).map fun e =>
    .stack j (slice p ((j + e + 1) % p) (p - 1 - e))

end Tables

/-- A script on numbered slots, as one on `q + 1` slots. -/
def onSlots (q : ℕ) (as : List (Action ℕ)) : Script (Fin (q + 1)) := as.map fun
  | .riffle i => .riffle (.ofNat _ i)
  | .cut i j k => .cut (.ofNat _ i) (.ofNat _ j) k
  | .stack i j => .stack (.ofNat _ i) (.ofNat _ j)

/-- A map of positions that is one to one, as a permutation. -/
lemma exists_shift {k : ℕ → ℕ} (lt : ∀ i < N, k i < N) (nodup : ((List.range N).map k).Nodup) :
    ∃ K : Deck N, ∀ i < N, card K i = k i := by
  have inj : Injective fun i : Fin N => (⟨k i, lt i i.isLt⟩ : Fin N) := fun i j e =>
    Fin.ext (List.inj_on_of_nodup_map nodup (List.mem_range.mpr i.isLt)
      (List.mem_range.mpr j.isLt) (congrArg Fin.val e))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), fun i h => by
    simp [card, h]⟩

end Shufflemath.HumanTime
