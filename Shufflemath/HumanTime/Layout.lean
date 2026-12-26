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

/-- The same with the route `route m` in front of the last `m` phases. -/
def dealsBy (slot : Fin p → ι) (route : ℕ → Script ι) (finish : Script ι) :
    (Fin p → ℕ) → List (Fin p → ℕ) → Script ι
  | r, [] => sweepScript slot r (List.finRange p) ++ finish
  | r, r' :: rs => sweepScript slot r (List.finRange p) ++ (route (rs.length + 1) ++ dealsBy slot route finish r' rs)

omit [DecidableEq ι] in
lemma dealsBy_const (slot : Fin p → ι) (route finish : Script ι) (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) :
    dealsBy slot (fun _ => route) finish r rs = deals slot route finish r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons r' rs ih => rw [dealsBy, deals, ih]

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

theorem deals_eq_plans {route : ℕ → Script ι} {K : ℕ → Deck N}
    (D : ∀ m, Deals N n who slot a b start (route m) finish (K m)) {f : (ι → List ℕ) → ℝ}
    (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) (σ : Deck N) :
    (dealsBy slot route finish r rs).expect f (laid n who (card σ)) =
      plans (fun m => shift (K m)) (fun r => sweep (fun u => pilePasses hs u (r u)) (List.finRange p))
        (fun τ => f (onePile b (deck (τ * (K 0)⁻¹)))) (r :: rs) σ := by
  induction rs generalizing r σ with
  | nil =>
    rw [dealsBy, Script.expect_append, expect_sweep hs (D 0).holds, plans]
    congr 1; funext τ
    rw [Script.expect_still (D 0).still.2.2, (D 0).finish_deck, plans, shift, List.length_nil, mul_inv_cancel_right]
  | cons r' rs ih =>
    rw [dealsBy, Script.expect_append, expect_sweep hs (D 0).holds, plans]
    congr 1; funext τ
    rw [Script.expect_append, Script.expect_still (D _).still.2.1, (D _).route_deck hs]
    exact ih r' _

theorem Deals.eq_plan (D : Deals N n who slot a b start route finish K) {f : (ι → List ℕ) → ℝ}
    (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) (σ : Deck N) :
    (deals slot route finish r rs).expect f (laid n who (card σ)) =
      plan (shift K) (fun r => sweep (fun u => pilePasses hs u (r u)) (List.finRange p))
        (fun τ => f (onePile b (deck (τ * K⁻¹)))) (r :: rs) σ := by
  rw [← dealsBy_const, ← plans_const, deals_eq_plans hs fun _ => D]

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

/-- The same for alternating routes, in every window. -/
def MixesBy (K : ℕ → Deck N) (q : ℕ → ℚ) : Prop := ∀ m k (G : Deck N → ℝ) (w : ℝ), Within w G → ∀ σ,
  |chain (ideal hs) (fun m => shift (K m)) m (k + 1) G σ - avg G| ≤ w * q k

/-- `e` bounds the error of the phase `r`. -/
def Near (r : Fin p → ℕ) (e : ℚ) : Prop := ∀ (G : Deck N → ℝ) (w : ℝ), Within w G → ∀ σ,
  |ex (phases hs r σ) G - ex (ideal hs σ) G| ≤ w * e

/-- `e` bounds the error of the phase `r` behind an ideal phase and the route. -/
def Behind (K : Deck N) (r : Fin p → ℕ) (e : ℚ) : Prop := ∀ (G : Deck N → ℝ) (w : ℝ),
  Within w G → ∀ σ, |idealStep (ideal hs) (shift K)
    (fun y => ex (phases hs r y) G - ex (ideal hs y) G) σ| ≤ w * e

/-- If the ideal chain mixes at rate `q` and `e` bounds the errors of the phases, the script is within
`planTV q` of uniform. -/
theorem deals_tv_le [Fintype ι] {cap : ℕ} {route : ℕ → Script ι} {K : ℕ → Deck N}
    (D : ∀ m, Deals N n who slot a b start (route m) finish (K m))
    {q : ℕ → ℚ} (hq : MixesBy hs K q) {e : (Fin p → ℕ) → ℚ × ℚ} {r : Fin p → ℕ} {rs : List (Fin p → ℕ)}
    (he : ∀ x ∈ r :: rs, Near hs x (e x).1 ∧ ∀ m, Behind hs (K m) x (e x).2)
    (h : (start ++ dealsBy slot route finish r rs).Plays cap N a b) :
    (start ++ dealsBy slot route finish r rs).tv N a b ≤ (planTV q ((r :: rs).map e) : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have near := plans_near (avg_phases hs) (avg_ideal_piles hs) hq ((within_event E).comp fun τ => τ * (K 0)⁻¹)
    (fun m => (Equiv.mulRight (K m)).bijective) (ideal_twice hs) (e := fun x => (e x).1) (e' := fun x => (e x).2)
    r rs (fun x hx => (he x hx).1) (fun m x hx => (he x hx).2 m) 1
  rw [avg_shift (K 0)⁻¹ fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0, avg_event] at near
  rw [Script.expect_append, Script.expect_still (D 0).still.1, (D 0).start_eq,
    laid_congr (g := card (1 : Deck N)) hs (fun i h => by simp [card, h]), deals_eq_plans hs D]
  simp only [onePile_same]
  have := (abs_le.mp near).1
  unfold phases at this
  linarith

theorem Deals.tv_le [Fintype ι] {cap : ℕ} (D : Deals N n who slot a b start route finish K)
    {q : ℕ → ℚ} (hq : Mixes hs K q) {e : (Fin p → ℕ) → ℚ × ℚ} {r : Fin p → ℕ} {rs : List (Fin p → ℕ)}
    (he : ∀ x ∈ r :: rs, Near hs x (e x).1 ∧ Behind hs K x (e x).2)
    (h : (start ++ deals slot route finish r rs).Plays cap N a b) :
    (start ++ deals slot route finish r rs).tv N a b ≤ (planTV q ((r :: rs).map e) : ℚ) := by
  rw [← dealsBy_const] at h ⊢
  exact deals_tv_le hs (fun _ => D) (fun m k G w hG σ => by rw [chain_const]; exact hq k G w hG σ)
    (fun x hx => ⟨(he x hx).1, fun _ => (he x hx).2⟩) h

/-! ### Routes given by a table -/

section Tables

variable (p)

/-- Pile `i` lies in slot `i p`, and the slots to its right are for its slices. -/
def slice (i e : ℕ) : ℕ := i * p + e

/-- The piles that pile `i` sends cards to, starting from `i` and in the order of the piles (mod `p`). -/
def partners (T : ℕ → ℕ → ℕ) (i : ℕ) : List ℕ := ((List.range p).map fun e => (i + e) % p).filter fun j => T i j ≠ 0

/-- Cut every pile `i` into slices of `T i i, T i j, …` cards for its partners `j`, then stack the
slices meant for pile `j` under the one that is there, in the order of the partners of `j`.  For a symmetric
`T` that deals every pile evenly around, or does so inside groups of piles, the route undoes itself. -/
def tableRoute (T : ℕ → ℕ → ℕ) : List (Action ℕ) :=
  ((List.range p).flatMap fun i => (partners p T i).dropLast.zipIdx.map fun (j, e) =>
    .cut (slice p i e) (slice p i (e + 1)) (T i j)) ++
  (List.range p).flatMap fun j => (partners p T j).tail.map fun i =>
    .stack (slice p j 0) (slice p i ((partners p T i).idxOf j))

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
