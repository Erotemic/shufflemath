module

public import Shufflemath.HumanTime.AnyRiffle
public import Shufflemath.HumanTime.Sizes
public import Shufflemath.HumanTime.Sweep

@[expose] public section

/-!
# A plan for every deck

Lay the deck out in a row of `m + 1` piles of half a hand, `b` cards each (the last may be smaller).  For `i = 0, ..., m - 1` stack pile `i + 1`
under pile `i`, riffle, and cut the packet back into two; repeat this sweep.  Nothing is carried past another pile.  `every_deck_reaches`: this
comes as close to uniform as wanted, for every deck and every hand of at least two cards.

The script is run with any law `Q` of a riffle (`row_reaches_by`); all that matters is how far it leaves a window from uniform.
-/

namespace Shufflemath.HumanTime

open Function Finset Equiv FiniteDeck

variable {α : Type*} {N m b : ℕ}

/-! ### Lists -/

/-- Slot `i`. -/
def at' (m i : ℕ) : Fin (m + 1) := Fin.ofNat (m + 1) i

lemma at_val {i : ℕ} (h : i ≤ m) : (at' m i : ℕ) = i := Nat.mod_eq_of_lt (by omega)

lemma eq_at {i : ℕ} (h : i ≤ m) (x : Fin (m + 1)) : x = at' m i ↔ (x : ℕ) = i := by rw [Fin.ext_iff, at_val h]

/-- The deck in blocks of `b`. -/
def rows (m b : ℕ) (L : List α) (x : Fin (m + 1)) : List α := (L.drop (x * b)).take b

/-- Block `i + 1` is under block `i`. -/
def opened (m b i : ℕ) (L : List α) (x : Fin (m + 1)) : List α :=
  if (x : ℕ) = i then (L.drop (i * b)).take (2 * b) else if (x : ℕ) = i + 1 then [] else (L.drop (x * b)).take b

/-- The first `j` blocks are laid out. -/
def laying (m b j : ℕ) (L : List α) (x : Fin (m + 1)) : List α :=
  if (x : ℕ) < j then (L.drop (x * b)).take b else if (x : ℕ) = j then L.drop (j * b) else []

/-- The first `j + 1` blocks are together again. -/
def joining (m b j : ℕ) (L : List α) (x : Fin (m + 1)) : List α :=
  if (x : ℕ) = 0 then L.take ((j + 1) * b) else if (x : ℕ) ≤ j then [] else (L.drop (x * b)).take b

lemma stack_rows {i : ℕ} (hi : i < m) (L : List α) : doStack (at' m i) (at' m (i + 1)) (rows m b L) = opened m b i L := by
  funext x
  simp only [doStack, update_apply, eq_at (show i ≤ m by omega), eq_at (show i + 1 ≤ m by omega), rows, opened, at_val (show i ≤ m by omega),
    at_val (show i + 1 ≤ m by omega)]
  split_ifs with h1 h2 <;> try omega
  · rfl
  · rw [two_mul, List.take_add, List.drop_drop, add_mul, one_mul]
  · rfl

lemma cut_opened {i : ℕ} (hi : i < m) (L : List α) : doCut (at' m i) (at' m (i + 1)) b (opened m b i L) = rows m b L := by
  funext x
  simp only [doCut, update_apply, eq_at (show i ≤ m by omega), eq_at (show i + 1 ≤ m by omega), rows, opened, at_val (show i ≤ m by omega)]
  split_ifs with h1 h2 <;> try omega
  · rw [h1, List.take_take, min_eq_left (by omega)]
  · rw [h2, List.drop_take, List.drop_drop, add_mul, one_mul]; congr 1; omega
  · rfl

lemma cut_laying {j : ℕ} (hj : j < m) (L : List α) : doCut (at' m j) (at' m (j + 1)) b (laying m b j L) = laying m b (j + 1) L := by
  funext x
  simp only [doCut, update_apply, eq_at (show j ≤ m by omega), eq_at (show j + 1 ≤ m by omega), laying, at_val (show j ≤ m by omega)]
  split_ifs <;> try omega
  · rename_i h _ _; rw [h]
  · rw [List.drop_drop, add_mul, one_mul]
  all_goals rfl

lemma laying_zero (L : List α) : laying m b 0 L = onePile 0 L := by
  funext x
  simp only [laying, onePile, update_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | simp

lemma laying_all {L : List α} (hN : L.length ≤ (m + 1) * b) : laying m b m L = rows m b L := by
  funext x
  have := x.isLt
  simp only [laying, rows]
  split_ifs with h1 h2
  · rfl
  · rw [h2, List.take_of_length_le]; rw [List.length_drop]; rw [add_mul] at hN; omega
  · omega

lemma stack_joining {j : ℕ} (hj : j < m) (L : List α) : doStack 0 (at' m (j + 1)) (joining m b j L) = joining m b (j + 1) L := by
  funext x
  simp only [doStack, update_apply, eq_at (show j + 1 ≤ m by omega), joining, at_val (show j + 1 ≤ m by omega), Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | rfl | (rw [add_mul (j + 1) 1 b, one_mul, List.take_add]; done) | simp_all

lemma joining_zero (L : List α) : joining m b 0 L = rows m b L := by
  funext x
  simp only [joining, rows]
  split_ifs with h1 h2
  · simp [h1]
  · omega
  · rfl

lemma joining_all {L : List α} (hN : L.length ≤ (m + 1) * b) : joining m b m L = onePile 0 L := by
  funext x
  have := x.isLt
  simp only [joining, onePile, update_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | omega | rfl | exact List.take_of_length_le hN

/-! ### Windows -/

/-- Cards in window `i`. -/
abbrev wide (N b i : ℕ) : ℕ := min (2 * b) (N - i * b)

lemma wide_lt {i : ℕ} (j : Fin (wide N b i)) : (j : ℕ) < 2 * b ∧ i * b + j < N := by
  have : (j : ℕ) < min (2 * b) (N - i * b) := j.isLt
  omega

/-- Place `j` of window `i`. -/
def spot {i : ℕ} (j : Fin (wide N b i)) : Fin N := ⟨i * b + j, (wide_lt j).2⟩

lemma exists_spot {i : ℕ} {x : Fin N} (h : i * b ≤ (x : ℕ) ∧ (x : ℕ) < (i + 2) * b) : ∃ j : Fin (wide N b i), spot j = x := by
  have e : (i + 2) * b = i * b + 2 * b := by ring
  have := x.isLt
  exact ⟨⟨x - i * b, show _ < min _ _ by omega⟩, Fin.ext (by simp only [spot]; omega)⟩

lemma spot_in {i : ℕ} (j : Fin (wide N b i)) : i * b ≤ (spot j : ℕ) ∧ (spot j : ℕ) < (i + 2) * b := by
  have e : (i + 2) * b = i * b + 2 * b := by ring
  have := (wide_lt j).1
  simp only [spot]; omega

def spots (N b i : ℕ) : Fin (wide N b i) ↪ Fin N :=
  ⟨spot, fun x y h => Fin.ext (by have := congrArg Fin.val h; simp only [spot] at this; omega)⟩

/-- A move inside window `i`. -/
noncomputable def inner (N b i : ℕ) : Perm (Fin (wide N b i)) →* Perm (Fin N) := Perm.viaEmbeddingHom (spots N b i)

lemma inner_in {i : ℕ} (q : Perm (Fin (wide N b i))) (j : Fin (wide N b i)) : inner N b i q (spot j) = spot (q j) :=
  Perm.viaEmbedding_apply q (spots N b i) j

lemma inner_out {i : ℕ} (q : Perm (Fin (wide N b i))) (x : Fin N) (h : ¬(i * b ≤ (x : ℕ) ∧ (x : ℕ) < (i + 2) * b)) :
    inner N b i q x = x := by
  refine Perm.viaEmbedding_apply_of_notMem q (spots N b i) x ?_
  rintro ⟨j, rfl⟩
  exact h (spot_in j)

lemma exists_inner {i : ℕ} {w : Perm (Fin N)} (hw : w ∈ inWindow N b i) : ∃ q, inner N b i q = w := by
  have mem : ∀ j : Fin (wide N b i), ∃ k : Fin (wide N b i), spot k = w (spot j) := fun j => exists_spot (by
    by_contra h
    exact h (by rw [w.injective (hw _ h)]; exact spot_in j))
  choose g hg using mem
  have inj : Injective g := fun x y h => (spots N b i).injective (w.injective (by
    change w (spot x) = w (spot y)
    rw [← hg, ← hg, h]))
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), Equiv.ext fun x => ?_⟩
  by_cases h : i * b ≤ (x : ℕ) ∧ (x : ℕ) < (i + 2) * b
  · obtain ⟨j, rfl⟩ := exists_spot h
    rw [inner_in]; exact hg j
  · rw [inner_out _ x h, hw x h]

/-- Window `i` made uniform. -/
noncomputable def evenly (N b i : ℕ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ℝ := avg fun q => f (σ * inner N b i q)

lemma evenly_averages (i : ℕ) : Averages (evenly N b i) (inWindow N b i) := by
  have still : ∀ f, ∀ w ∈ inWindow N b i, ∀ σ, evenly N b i f (σ * w) = evenly N b i f σ := fun f w hw σ => by
    obtain ⟨p, rfl⟩ := exists_inner hw
    refine Eq.trans (congrArg avg (funext fun q => ?_)) (avg_mul_left p fun q => f (σ * inner N b i q))
    rw [map_mul, mul_assoc]
  refine ⟨still, fun f => ?_, fun f => ?_⟩
  · have cross : (avg fun σ => f σ * evenly N b i f σ) = avg fun σ => evenly N b i f σ ^ 2 := by
      have e : ∀ σ, evenly N b i f σ ^ 2 = avg fun q => f (σ * inner N b i q) * evenly N b i f (σ * inner N b i q) := fun σ => by
        have : ∀ q, f (σ * inner N b i q) * evenly N b i f (σ * inner N b i q) = evenly N b i f σ * f (σ * inner N b i q) := fun q => by
          rw [still f _ (fun x hx => inner_out q x hx) σ, mul_comm]
        simp only [this]
        rw [avg_mul, sq]; rfl
      simp only [e]
      rw [avg_comm]
      exact ((congrArg avg (funext fun q => avg_shift _ fun σ => f σ * evenly N b i f σ)).trans (avg_same _)).symm
    have e : (avg fun σ => (f σ - evenly N b i f σ) ^ 2) =
        (avg fun σ => f σ ^ 2) + (-2 * (avg fun σ => f σ * evenly N b i f σ) + avg fun σ => evenly N b i f σ ^ 2) := by
      rw [← avg_mul, ← avg_add, ← avg_add]; exact congrArg avg (funext fun σ => by ring)
    rw [size_sq, size_sq, size_sq, e, cross]; ring
  · change (avg fun σ => avg fun q => f (σ * inner N b i q)) = _
    rw [avg_comm]
    exact (congrArg avg (funext fun q => avg_shift _ f)).trans (avg_same _)

/-- Window `i` riffled `r` times. -/
noncomputable def riffled (Q : WordLaw) (N b r i : ℕ) (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : ℝ :=
  (onePassBy Q (wide N b i))^[r] (fun q => f (σ * inner N b i q)) 1

/-- `r` passes leave a pile of `s` cards within `e` of uniform. -/
def Settles (Q : WordLaw) (r s : ℕ) (e : ℝ) : Prop := ∀ g : Perm (Fin s) → ℝ, Within 1 g → |(onePassBy Q s)^[r] g 1 - avg g| ≤ e

variable {Q : WordLaw}

/-- Errors add up. -/
lemma sweeps_near {r : ℕ} {e : ℝ} (l : List ℕ) (h : ∀ i ∈ l, Settles Q r (wide N b i) e) {f : Perm (Fin N) → ℝ}
    (hf : Within 1 f) (σ : Perm (Fin N)) : |sweeps (riffled Q N b r) f l σ - sweeps (evenly N b) f l σ| ≤ l.length * e := by
  have within : ∀ l : List ℕ, Within 1 (sweeps (riffled Q N b r) f l) := fun l => by
    induction l with
    | nil => exact hf
    | cons i l ih =>
      obtain ⟨lo, g⟩ := ih
      have M := passBy_mean Q r (1 : Perm (Fin (wide N b i)))
      exact ⟨lo, fun σ => ⟨(M.const lo).ge.trans (M.mono _ _ fun q _ => (g _).1), (M.mono _ _ fun q _ => (g _).2).trans (M.const _).le⟩⟩
  induction l generalizing σ with
  | nil => simp [sweeps]
  | cons i l ih =>
    have a : |riffled Q N b r i (sweeps (riffled Q N b r) f l) σ - evenly N b i (sweeps (riffled Q N b r) f l) σ| ≤ e :=
      h i (.head _) _ ((within l).comp _)
    have b' : |evenly N b i (sweeps (riffled Q N b r) f l) σ - evenly N b i (sweeps (evenly N b) f l) σ| ≤ l.length * e := by
      unfold evenly
      rw [← avg_sub]
      exact (abs_avg_le _).trans ((avg_le_avg fun q => ih (fun i hi => h i (.tail _ hi)) _).trans (avg_same _).le)
    have t := abs_sub_le (riffled Q N b r i (sweeps (riffled Q N b r) f l) σ) (evenly N b i (sweeps (riffled Q N b r) f l) σ)
      (evenly N b i (sweeps (evenly N b) f l) σ)
    rw [List.length_cons]; push_cast
    change |riffled Q N b r i (sweeps (riffled Q N b r) f l) σ - evenly N b i (sweeps (evenly N b) f l) σ| ≤ _
    linarith

/-! ### The script -/

/-- Stack, riffle, cut. -/
def beat' (m b r i : ℕ) : Script (Fin (m + 1)) :=
  .stack (at' m i) (at' m (i + 1)) :: (List.replicate r (.riffle (at' m i)) ++ [.cut (at' m i) (at' m (i + 1)) b])

/-- One riffle law throughout is a way of handling the piles. -/
lemma handled_run {ι : Type*} [DecidableEq ι] (Q : WordLaw) {n : ℕ} (r : ι) (as : Script ι) :
    Handled n r as fun f => as.run Q f (newDeck n r) := by
  induction as using List.reverseRecOn with
  | nil => exact .new
  | append_singleton as a ih => simpa only [Script.run_snoc] using ih.step a Q.mixer

/-- Lay out, play the windows of `l`, gather. -/
def rowScript (m b r : ℕ) (l : List ℕ) : Script (Fin (m + 1)) :=
  (List.range m).map (fun j => .cut (at' m j) (at' m (j + 1)) b) ++ (l.flatMap (beat' m b r) ++ (List.range m).map fun j => .stack 0 (at' m (j + 1)))

lemma opened_riffle {i : ℕ} (hi : i < m) (σ : Perm (Fin N)) (q : Perm (Fin (wide N b i))) :
    update (opened m b i (deck σ)) (at' m i) (List.ofFn ((fun j => (σ (spot j) : ℕ)) ∘ q)) =
      opened m b i (deck (σ * inner N b i q)) := by
  have e : (i + 2) * b = i * b + 2 * b := by ring
  funext x
  simp only [update_apply, eq_at (show i ≤ m by omega), opened]
  split_ifs with h1 h2
  · refine List.ext_getElem (by simp [deck]) fun j h h' => ?_
    simp only [List.length_ofFn] at h
    have := inner_in q ⟨j, h⟩
    simp only [List.getElem_ofFn, comp_apply, deck, List.getElem_take, List.getElem_drop, Perm.mul_apply]
    exact congrArg (fun x => (σ x : ℕ)) this.symm
  · rfl
  · refine List.ext_getElem (by simp [deck]) fun j h h' => ?_
    simp only [deck, List.length_take, List.length_drop, List.length_ofFn] at h
    simp only [deck, List.getElem_take, List.getElem_drop, List.getElem_ofFn, Perm.mul_apply]
    rw [inner_out q _ fun a => ?_]
    simp only at a
    rcases lt_or_gt_of_ne h1 with c | c
    · have := Nat.mul_le_mul_right b (show (x : ℕ) + 1 ≤ i by omega)
      rw [add_mul] at this; omega
    · have := Nat.mul_le_mul_right b (show i + 2 ≤ (x : ℕ) by omega)
      omega

lemma Script.run_append {ι : Type*} [DecidableEq ι] (as bs : Script ι) (f : (ι → List ℕ) → ℝ) :
    Script.run Q (as ++ bs) f = Script.run Q as (Script.run Q bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, Script.run, ih]

lemma beat_eq {i r : ℕ} (hi : i < m) (f : (Fin (m + 1) → List ℕ) → ℝ) (σ : Perm (Fin N)) :
    (beat' m b r i).run Q f (rows m b (deck σ)) = riffled Q N b r i (fun τ => f (rows m b (deck τ))) σ := by
  change Script.run Q (_ ++ _) f (doStack _ _ _) = _
  rw [stack_rows hi, Script.run_append, run_passes Q (at' m i) r _ _ (fun j : Fin (wide N b i) => (σ (spot j) : ℕ))]
  · refine congrArg (fun g => (onePassBy Q (wide N b i))^[r] g 1) (funext fun q => ?_)
    rw [opened_riffle hi]
    exact congrArg f (cut_opened hi _)
  · simp only [opened, at_val (show i ≤ m by omega), ite_true]
    exact List.ext_getElem (by simp [deck]) fun j h h' => by simp [deck, spot]

lemma beats_eq {r : ℕ} (l : List ℕ) (hl : ∀ i ∈ l, i < m) (f : (Fin (m + 1) → List ℕ) → ℝ) (σ : Perm (Fin N)) :
    Script.run Q (l.flatMap (beat' m b r)) f (rows m b (deck σ)) = sweeps (riffled Q N b r) (fun τ => f (rows m b (deck τ))) l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, Script.run_append, beat_eq (hl i (.head _)), sweeps]
    exact congrArg (fun g => riffled Q N b r i g σ) (funext fun τ => ih (fun i hi => hl i (.tail _ hi)) τ)

lemma lay_eq (k : ℕ) (hk : k ≤ m) (f : (Fin (m + 1) → List ℕ) → ℝ) (L : List ℕ) :
    Script.run Q ((List.range k).map fun j => .cut (at' m j) (at' m (j + 1)) b) f (onePile 0 L) = f (laying m b k L) := by
  induction k generalizing f with
  | zero => rw [laying_zero]; rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, Script.run_append, ih (by omega)]
    exact congrArg f (cut_laying (by omega) L)

lemma join_eq (k : ℕ) (hk : k ≤ m) (f : (Fin (m + 1) → List ℕ) → ℝ) (L : List ℕ) :
    Script.run Q ((List.range k).map fun j => .stack 0 (at' m (j + 1))) f (rows m b L) = f (joining m b k L) := by
  induction k generalizing f with
  | zero => rw [joining_zero]; rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, Script.run_append, ih (by omega)]
    exact congrArg f (stack_joining (by omega) L)

/-! ### Counts -/

section Counts

variable {cap : ℕ} {D : List (Option ℕ)}

lemma Runs.one {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] {a : Action ι} {s : ι → ℕ} (h : a.Ok cap s) :
    Script.Runs cap Action.tallyOf [a] s (a.after s) (a.tallyOf s) := ⟨⟨h, trivial⟩, rfl, add_zero _⟩

lemma apart_next {i : ℕ} (hi : i < m) (s : Fin (m + 1) → ℕ) : ¬Apart (at' m i) (at' m (i + 1)) s := by
  rintro ⟨x, h | h, -⟩ <;> simp only [Fin.lt_def, at_val (show i ≤ m by omega), at_val (show i + 1 ≤ m by omega)] at h <;> omega

/-- `D` has a card in every block. -/
lemma lay_runs (b0 : 0 < b) (hD : m * b < D.length) (k : ℕ) (hk : k ≤ m) :
    Script.Runs cap Action.tallyOf ((List.range k).map fun j => .cut (at' m j) (at' m (j + 1)) b) (Script.lens (onePile 0 D))
      (Script.lens (laying m b k D)) (0, k, 0, 0) := by
  induction k with
  | zero => rw [laying_zero]; exact ⟨trivial, rfl, rfl⟩
  | succ k ih =>
    have big := Nat.mul_le_mul_right b (show k + 1 ≤ m by omega)
    rw [add_mul, one_mul] at big
    have ok : Action.Ok cap (.cut (at' m k) (at' m (k + 1)) b) (Script.lens (laying m b k D)) := by
      refine ⟨fun h => ?_, ?_, b0, ?_⟩
      · have := (eq_at (show k + 1 ≤ m by omega) _).mp h; rw [at_val (by omega)] at this; omega
      · simp [Script.lens, laying, at_val (show k + 1 ≤ m by omega)]
      · simp [Script.lens, laying, at_val (show k ≤ m by omega)]; omega
    have one := Runs.one ok
    have e := Script.lens_view (.cut (at' m k) (at' m (k + 1)) b) (laying m b k D)
    rw [← e] at one
    change Script.Runs _ _ _ _ (Script.lens (doCut _ _ _ _)) _ at one
    rw [cut_laying (by omega)] at one
    have := (ih (by omega)).append one
    rw [List.range_succ, List.map_append]
    simpa [Action.weigh, apart_next (show k < m by omega)] using this

lemma join_runs (b0 : 0 < b) (hD : m * b < D.length) (k : ℕ) (hk : k ≤ m) :
    Script.Runs cap Action.tallyOf ((List.range k).map fun j => .stack 0 (at' m (j + 1))) (Script.lens (rows m b D))
      (Script.lens (joining m b k D)) (0, 0, k, 0) := by
  induction k with
  | zero => rw [joining_zero]; exact ⟨trivial, rfl, rfl⟩
  | succ k ih =>
    have big := Nat.mul_le_mul_right b (show k + 1 ≤ m by omega)
    have ok : Action.Ok cap (.stack 0 (at' m (k + 1))) (Script.lens (joining m b k D)) := by
      refine ⟨fun h => ?_, ?_, ?_⟩
      · have := (eq_at (show k + 1 ≤ m by omega) _).mp h; simp at this
      · simp [Script.lens, joining]; constructor
        · omega
        · exact List.ne_nil_of_length_pos (by omega)
      · simp [Script.lens, joining, at_val (show k + 1 ≤ m by omega)]; omega
    have one := Runs.one ok
    have e := Script.lens_view (.stack 0 (at' m (k + 1))) (joining m b k D)
    rw [← e] at one
    change Script.Runs _ _ _ _ (Script.lens (doStack _ _ _)) _ at one
    rw [stack_joining (by omega)] at one
    have := (ih (by omega)).append one
    have near : ¬Apart 0 (at' m (k + 1)) (Script.lens (joining m b k D)) := by
      rintro ⟨x, h | h, ne⟩ <;> simp only [Fin.lt_def, at_val (show k + 1 ≤ m by omega), Fin.val_zero] at h
      · refine ne ?_
        simp only [Script.lens, joining]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
      · omega
    rw [List.range_succ, List.map_append]
    simpa [Action.weigh, near] using this

lemma beat_runs (b0 : 0 < b) (hcap : 2 * b ≤ cap) (hD : m * b < D.length) {i r : ℕ} (hi : i < m) :
    Script.Runs cap Action.tallyOf (beat' m b r i) (Script.lens (rows m b D)) (Script.lens (rows m b D)) (r, 1, 1, 0) := by
  have big := Nat.mul_le_mul_right b (show i + 1 ≤ m by omega)
  have big' : (i + 1) * b = i * b + b := by ring
  have ne : at' m i ≠ at' m (i + 1) := fun h => by
    have := (eq_at (show i + 1 ≤ m by omega) _).mp h; rw [at_val (by omega)] at this; omega
  have one := Runs.one (cap := cap) (a := .stack (at' m i) (at' m (i + 1))) (s := Script.lens (rows m b D)) (by
    refine ⟨ne, ?_, ?_⟩ <;> simp [Script.lens, rows, at_val (show i ≤ m by omega), at_val (show i + 1 ≤ m by omega)] <;> omega)
  rw [← Script.lens_view (.stack (at' m i) (at' m (i + 1))) (rows m b D)] at one
  change Script.Runs _ _ _ _ (Script.lens (doStack _ _ _)) _ at one
  rw [stack_rows hi] at one
  have len : Script.lens (opened m b i D) (at' m i) = min (2 * b) (D.length - i * b) := by
    simp [Script.lens, opened, at_val (show i ≤ m by omega)]
  have two := Script.Runs.passes (cap := cap) (f := Action.tallyOf) (i := at' m i) (s := Script.lens (opened m b i D)) (by rw [len]; omega)
    (by rw [len]; omega) r
  have three := Runs.one (cap := cap) (a := .cut (at' m i) (at' m (i + 1)) b) (s := Script.lens (opened m b i D)) (by
    refine ⟨ne, ?_, b0, ?_⟩
    · simp [Script.lens, opened, at_val (show i + 1 ≤ m by omega)]
    · rw [len]; omega)
  rw [← Script.lens_view (.cut (at' m i) (at' m (i + 1)) b) (opened m b i D)] at three
  change Script.Runs _ _ _ _ (Script.lens (doCut _ _ _ _)) _ at three
  rw [cut_opened hi] at three
  have := one.append (two.append three)
  simpa [Action.weigh, apart_next hi, beat'] using this

lemma row_runs (b0 : 0 < b) (hcap : 2 * b ≤ cap) (hD : m * b < D.length) (hD' : D.length ≤ (m + 1) * b) {r : ℕ} (l : List ℕ)
    (hl : ∀ i ∈ l, i < m) : Script.Runs cap Action.tallyOf (rowScript m b r l) (Script.lens (onePile 0 D)) (Script.lens (onePile 0 D))
      (l.length * r, l.length + m, l.length + m, 0) := by
  have mid : Script.Runs cap Action.tallyOf (l.flatMap (beat' m b r)) (Script.lens (rows m b D)) (Script.lens (rows m b D))
      (l.length * r, l.length, l.length, 0) := by
    induction l with
    | nil => rw [List.length_nil, zero_mul]; exact ⟨trivial, rfl, rfl⟩
    | cons i l ih =>
      have := (beat_runs (r := r) b0 hcap hD (hl i (.head _))).append (ih fun i hi => hl i (.tail _ hi))
      rw [List.flatMap_cons, List.length_cons]
      have e : (((l.length + 1) * r, l.length + 1, l.length + 1, 0) : ℕ × ℕ × ℕ × ℕ) = (r, 1, 1, 0) + (l.length * r, l.length, l.length, 0) := by
        simp [add_mul, add_comm]
      rw [e]; exact this
  have first := lay_runs (cap := cap) b0 hD m le_rfl
  have last := join_runs (cap := cap) b0 hD m le_rfl
  rw [laying_all hD'] at first
  rw [joining_all hD'] at last
  have := first.append (mid.append last)
  have e : ((0, m, 0, 0) + ((l.length * r, l.length, l.length, 0) + (0, 0, m, 0)) : ℕ × ℕ × ℕ × ℕ) =
      (l.length * r, l.length + m, l.length + m, 0) := by simp [add_comm]
  rw [e] at this; exact this

end Counts

/-! ### Distance -/

lemma sweeps_append {κ : Type*} (P : κ → (Perm (Fin N) → ℝ) → Perm (Fin N) → ℝ) (f : Perm (Fin N) → ℝ) (l l' : List κ) :
    sweeps P f (l ++ l') = sweeps P (sweeps P f l') l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append, sweeps, sweeps, ih]

/-- Sweeps after which a statistic of size `s` has size `s / 2` at most. -/
def slowness (m : ℕ) : ℕ := m ^ 3 * (m + 1) ^ 2

lemma sweep_contract (hm : 1 ≤ m) (hN : N ≤ (m + 1) * b) {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) :
    size (sweeps (evenly N b) f (List.range m)) ^ 2 ≤ (1 - 1 / (slowness m : ℕ)) * size f ^ 2 := by
  have g : 2 * ∑ i ∈ range m, (i + 1) = m * (m + 1) := by
    have := Finset.sum_range_id_mul_two (m + 1)
    rw [Finset.sum_range_succ'] at this
    rw [Nat.add_sub_cancel] at this; linarith
  have pos : 0 < ∑ i ∈ range m, (i + 1) := by nlinarith
  have := sweeps_contract (fun i => evenly_averages (N := N) (b := b) i) (l := List.range m) pos (by simp; omega)
    (fun π => ⟨_, le_rfl, word_all hm hN π⟩) h0
  rwa [List.length_range, show 4 * (∑ i ∈ range m, (i + 1)) ^ 2 * m = slowness m by
    rw [show 4 * (∑ i ∈ range m, (i + 1)) ^ 2 = (2 * ∑ i ∈ range m, (i + 1)) ^ 2 by ring, g, slowness]; ring] at this

/-- `T` sweeps. -/
def rounds' (m T : ℕ) : List ℕ := (List.replicate T (List.range m)).flatten

lemma rounds_length (m T : ℕ) : (rounds' m T).length = T * m := by simp [rounds']

lemma rounds_mem {m T i : ℕ} (h : i ∈ rounds' m T) : i < m := by
  obtain ⟨l, h1, h2⟩ := List.mem_flatten.mp h
  rw [(List.mem_replicate.mp h1).2] at h2; exact List.mem_range.mp h2

lemma rounds_contract (hm : 1 ≤ m) (hN : N ≤ (m + 1) * b) (T : ℕ) {f : Perm (Fin N) → ℝ} (h0 : avg f = 0) :
    size (sweeps (evenly N b) f (rounds' m T)) ^ 2 ≤ (1 - 1 / (slowness m : ℕ)) ^ T * size f ^ 2 := by
  have R1 : (1 : ℝ) ≤ (slowness m : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by unfold slowness; positivity)
  have q0 : (0 : ℝ) ≤ 1 - 1 / (slowness m : ℕ) := by rw [sub_nonneg, div_le_one (by linarith)]; exact R1
  induction T with
  | zero => simp [rounds', sweeps]
  | succ T ih =>
    have e : rounds' m (T + 1) = List.range m ++ rounds' m T := by simp [rounds', List.replicate_succ]
    rw [e, sweeps_append, pow_succ' (1 - 1 / ((slowness m : ℕ) : ℝ)), mul_assoc]
    exact (sweep_contract hm hN (by rw [avg_sweeps fun i => evenly_averages i]; exact h0)).trans (mul_le_mul_of_nonneg_left ih q0)

/-- A small mean square is small everywhere, at the price of the number of orders. -/
lemma abs_le_size (f : Perm (Fin N) → ℝ) (σ : Perm (Fin N)) : f σ ^ 2 ≤ N.factorial * size f ^ 2 := by
  have : (0 : ℝ) < N.factorial := by positivity
  rw [size_sq, avg, Fintype.card_perm, Fintype.card_fin, mul_div_cancel₀ _ this.ne']
  exact Finset.single_le_sum (f := fun σ => f σ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ σ)

/-- **After enough sweeps every start looks alike.** -/
lemma rounds_uniform (hm : 1 ≤ m) (hN : N ≤ (m + 1) * b) {D k : ℕ} (hD : N.factorial ≤ 2 ^ D) {f : Perm (Fin N) → ℝ}
    (h01 : ∀ σ, f σ = 0 ∨ f σ = 1) (σ : Perm (Fin N)) :
    |sweeps (evenly N b) f (rounds' m (slowness m * (D + 2 * k))) σ - avg f| ≤ 1 / 2 ^ k := by
  have R1 : 1 ≤ slowness m := Nat.one_le_iff_ne_zero.mpr (by unfold slowness; positivity)
  have a0 : 0 ≤ avg f := by
    have := avg_le_avg (f := fun _ : Perm (Fin N) => (0 : ℝ)) (g := f) fun σ => by rcases h01 σ with h | h <;> rw [h]; norm_num
    rwa [avg_same] at this
  have a1 : avg f ≤ 1 := (avg_le_avg fun σ => by rcases h01 σ with h | h <;> rw [h]; norm_num).trans (avg_same 1).le
  set g : Perm (Fin N) → ℝ := fun σ => f σ - avg f with hg
  have g0 : avg g = 0 := by rw [hg, avg_sub, avg_same, sub_self]
  have gs : size g ^ 2 ≤ 1 := by
    rw [size_sq]
    exact (avg_le_avg fun σ => by rcases h01 σ with h | h <;> simp only [hg, h] <;> nlinarith).trans (avg_same 1).le
  have lin : ∀ l : List ℕ, ∀ σ, sweeps (evenly N b) g l σ = sweeps (evenly N b) f l σ - avg f := fun l => by
    induction l with
    | nil => intro σ; rfl
    | cons i l ih =>
      intro σ
      change (avg fun q => sweeps (evenly N b) g l _) = (avg fun q => sweeps (evenly N b) f l _) - _
      simp only [ih]; rw [avg_sub, avg_same]
  rw [← lin]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have half : ((1 : ℝ) - 1 / (slowness m : ℕ)) ^ slowness m ≤ 1 / 2 := by
    have R0 : (0 : ℝ) < (slowness m : ℕ) := by exact_mod_cast R1
    have e1 : (1 : ℝ) - 1 / (slowness m : ℕ) ≤ Real.exp (-(1 / (slowness m : ℕ))) := by
      have := Real.add_one_le_exp (-(1 / ((slowness m : ℕ) : ℝ))); linarith
    have q0 : (0 : ℝ) ≤ 1 - 1 / (slowness m : ℕ) := by rw [sub_nonneg, div_le_one R0]; exact_mod_cast R1
    refine (pow_le_pow_left₀ q0 e1 _).trans ?_
    rw [← Real.exp_natCast_mul, show ((slowness m : ℕ) : ℝ) * -(1 / (slowness m : ℕ)) = -1 by field_simp, Real.exp_neg, one_div]
    have := Real.add_one_le_exp (1 : ℝ)
    exact inv_anti₀ (by norm_num) (by linarith)
  have q0 : (0 : ℝ) ≤ 1 - 1 / (slowness m : ℕ) := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast R1)]; exact_mod_cast R1
  have main := rounds_contract (N := N) (b := b) hm hN (slowness m * (D + 2 * k)) g0
  have fac : (N.factorial : ℝ) ≤ 2 ^ D := by exact_mod_cast hD
  refine (abs_le_size _ σ).trans ?_
  calc _ ≤ (2 : ℝ) ^ D * ((1 / 2) ^ (D + 2 * k) * 1) := by
        refine mul_le_mul fac (main.trans (mul_le_mul ?_ gs (sq_nonneg _) (by positivity))) (sq_nonneg _) (by positivity)
        rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg q0 _) half _
    _ = _ := by rw [pow_add, pow_mul' (1 / 2 : ℝ) 2 k]; simp only [one_div, inv_pow]; field_simp

/-- **The plan**, for any riffle: `b` cards a block, `m + 1` blocks, `r` riffles a window. -/
theorem row_reaches_by {cap r D k : ℕ} {e : ℝ} (hm : 1 ≤ m) (b0 : 0 < b) (hcap : 2 * b ≤ cap) (lo : m * b < N) (hi : N ≤ (m + 1) * b)
    (hD : N.factorial ≤ 2 ^ D) (he : ∀ i < m, Settles Q r (wide N b i) e) :
    let T := slowness m * (D + 2 * k)
    ∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap N 0 0 ∧ as.tvBy Q N 0 0 ≤ 1 / 2 ^ k + T * m * e ∧
      as.total Action.tally (newView N 0) = (T * m * r, T * m + m, T * m + m, 0) := by
  intro T
  have runs := row_runs (cap := cap) (D := (List.range N).map some) (r := r) b0 hcap (by simpa using lo) (by simpa using hi) (rounds' m T)
    fun i h => rounds_mem h
  have size : Script.lens (onePile (0 : Fin (m + 1)) ((List.range N).map some)) = onlySize 0 N := by
    funext x; simp only [Script.lens, onlySize, onePile, update_apply]; split_ifs <;> simp
  rw [size, rounds_length] at runs
  obtain ⟨plays, count⟩ := runs.plays (b := 0) Script.tally_lens fun i hi => by simp [onlySize, hi]
  refine ⟨m, _, plays, ((handled_run Q 0 _).isLaw plays.legal).tv_le plays.ends fun E _ => ?_, count⟩
  have start : newDeck N (0 : Fin (m + 1)) = onePile 0 (deck (1 : Perm (Fin N))) := by
    rw [newDeck]; exact congrArg _ (List.ext_getElem (by simp [deck]) (by simp [deck]))
  have L : ∀ σ : Perm (Fin N), (deck σ).length ≤ (m + 1) * b := fun σ => by simpa [deck] using hi
  rw [start, rowScript, Script.run_append, lay_eq m le_rfl, laying_all (L 1), Script.run_append, beats_eq _ fun i h => rounds_mem h]
  simp only [join_eq m le_rfl, joining_all (L _), onePile_same]
  have near := sweeps_near (Q := Q) (N := N) (b := b) (r := r) (e := e) (rounds' m T) (fun i h => he i (rounds_mem h)) (within_event E) 1
  have far := rounds_uniform (N := N) (b := b) (k := k) hm hi hD (f := fun σ => if E (deck σ) then 1 else 0) (fun σ => by split_ifs <;> simp) 1
  rw [avg_event] at far
  rw [rounds_length] at near
  push_cast at near
  linarith [(abs_le.mp near).1, (abs_le.mp far).1]

/-- **The plan**, for ideal riffles. -/
theorem row_reaches {cap r D k : ℕ} {e : ℚ} (hm : 1 ≤ m) (b0 : 0 < b) (hcap : 2 * b ≤ cap) (lo : m * b < N) (hi : N ≤ (m + 1) * b)
    (hD : N.factorial ≤ 2 ^ D) (he : ∀ n, 0 < n → n ≤ N → rifflePassTV n r ≤ e) :
    let T := slowness m * (D + 2 * k)
    Reaches cap N (1 / 2 ^ k + T * m * e) (T * m * r, T * m + m, T * m + m, 0) := by
  intro T
  obtain ⟨p, as, h1, h2, h3⟩ := row_reaches_by (Q := .coin) (r := r) (k := k) (e := e) hm b0 hcap lo hi hD fun i im g hg => by
    have := Nat.mul_le_mul_right b (show i + 1 ≤ m from im)
    rw [add_mul] at this
    have : 0 < min (2 * b) (N - i * b) ∧ min (2 * b) (N - i * b) ≤ N := by omega
    refine (passBy_coin this.1 r hg 1).trans ?_
    rw [one_mul]; exact_mod_cast he _ this.1 this.2
  rw [Script.tvBy_coin] at h2
  exact ⟨p, as, h1, by push_cast; exact h2, h3⟩

end Shufflemath.HumanTime
