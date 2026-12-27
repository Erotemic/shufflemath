module

public import Shufflemath.HumanTime.Answer
public import Shufflemath.HumanTime.Draws

@[expose] public section

/-!
# From steps on a row to scripts on slots, and back

`Definitions.lean` speaks of a row of piles; most proofs speak of a `Script` whose piles lie in named slots.  `Steps.as_script`: whatever can be done
in a row can be done by a script with as many riffles and cuts.  So a minimum for all scripts is one for all lists of steps
(`Shuffles.script`), and a proved plan `Shuffles` in the sense of `Definitions.lean` (`Steps.Works.shuffles`).
-/

namespace Shufflemath.HumanTime

open Function

section row

variable {ι α : Type*}

/-- `S` seen as a row: the piles in the slots `occ`, from left to right, and no others. -/
def Seats (occ : List ι) (D : ι → List α) : Prop := occ.Nodup ∧ ∀ i, i ∈ occ ↔ D i ≠ []

lemma row_at {occ : List ι} {p : ℕ} (h : p < occ.length) (D : ι → List α) : (occ.map D).getD p [] = D occ[p] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma len_at {occ : List ι} {p : ℕ} (h : p < occ.length) (D : ι → List α) : (occ.map fun i => (D i).length).getD p 0 = (D occ[p]).length := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma len_beyond {occ : List ι} {p : ℕ} (h : ¬p < occ.length) (D : ι → List α) : (occ.map fun i => (D i).length).getD p 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)]

end row

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- What the script `as`, run where the piles have the sizes of `D`, has to do with the steps `st` on the row `occ`. -/
def RowIsScript (cap : ℕ) (st : Steps) (s' : List ℕ) (occ : List ι) (D : ι → List (Option ℕ)) : Prop :=
  ∃ (as : Script ι) (occ' : List ι), as.Legal cap D ∧ Seats occ' (as.view D) ∧ (occ'.map fun i => (as.view D i).length) = s' ∧
    as.total Action.passCount D = st.riffles ∧ as.total Action.cutCount D = st.cuts ∧
    ∀ (S : ι → List ℕ) (g : (ι → List ℕ) → ℝ) (f : List (List ℕ) → ℝ), (∀ i, (S i).length = (D i).length) →
      (∀ S' : ι → List ℕ, (∀ i, (S' i).length = (as.view D i).length) → g S' = f (occ'.map S')) → as.expect g S = st.expect f (occ.map S)

/-- **Steps on a row are a script**, if there are enough slots. -/
theorem row_is_script {cap : ℕ} {s' : List ℕ} (st : Steps) : ∀ {occ : List ι} {D : ι → List (Option ℕ)}, Seats occ D →
    occ.length + st.length ≤ Fintype.card ι → st.Ok cap s' (occ.map fun i => (D i).length) → RowIsScript cap st s' occ D := by
  induction st with
  | nil => exact fun {occ D} seats _ ok => ⟨[], occ, trivial, seats, ok, rfl, rfl, fun S g f len h => h S len⟩
  | cons a st ih =>
    intro occ D seats room ok
    obtain ⟨nd, mem⟩ := seats
    obtain ⟨can, ok⟩ := ok
    simp only [List.length_cons] at room
    cases a with
    | riffle p r =>
      induction r generalizing D with
      | zero =>
        obtain ⟨as, occ', h⟩ := ih ⟨nd, mem⟩ (by omega) ok
        exact ⟨as, occ', by simpa [Steps.riffles, Steps.cuts, Steps.expect, Step.expect] using h⟩
      | succ r step =>
        obtain ⟨two, le⟩ := can
        have hp : p < occ.length := by by_contra c; rw [len_beyond c] at two; omega
        rw [len_at hp] at two le
        have lens : ∀ i, ((Action.riffle occ[p]).view D i).length = (D i).length := fun i => by
          by_cases e : i = occ[p]
          · subst e; simp [Action.view]
          · simp [Action.view, update_of_ne e]
        have sizes : (occ.map fun i => ((Action.riffle occ[p]).view D i).length) = occ.map fun i => (D i).length := by simp only [lens]
        obtain ⟨as, occ', legal, seats', ends, passes, cuts, law⟩ := step (D := (Action.riffle occ[p]).view D)
          (fun i => (mem i).trans (by rw [← List.length_pos_iff, ← List.length_pos_iff, lens]))
          (by rw [sizes]; exact ⟨by rw [len_at hp]; exact two, by rw [len_at hp]; exact le⟩) (by rw [sizes]; exact ok)
        refine ⟨.riffle occ[p] :: as, occ', ⟨⟨two, le⟩, legal⟩, seats', ends, ?_, ?_, fun S g f len h => ?_⟩
        · simp only [Script.total, passes, Action.passCount, Steps.riffles]; omega
        · simp only [Script.total, cuts, Action.cutCount, Steps.cuts]; omega
        · change coin _ _ = (Step.once p)^[r + 1] _ _
          rw [iterate_succ_apply', Step.once_eq_coin, row_at hp]
          refine coin_congr fun w hw => ?_
          have e : occ.idxOf occ[p] = p := nd.idxOf_getElem p hp
          have := row_set nd (i := occ[p]) S (riffle w (S occ[p]))
          rw [e] at this
          rw [this]
          refine law _ g f (fun i => ?_) h
          rw [lens]
          by_cases c : i = occ[p]
          · subst c; rw [update_self, length_riffle hw, len]
          · rw [update_of_ne c, len]
    | cut p k =>
      obtain ⟨k0, kl⟩ := can
      have hp : p < occ.length := by by_contra c; rw [len_beyond c] at kl; omega
      rw [len_at hp] at kl
      obtain ⟨j, hj⟩ : ∃ j, j ∉ occ := by
        by_contra! all
        have := Finset.card_le_card (fun i _ => List.mem_toFinset.mpr (all i) : (Finset.univ : Finset ι) ⊆ occ.toFinset)
        rw [Finset.card_univ, List.toFinset_card_of_nodup nd] at this
        omega
      have dj : D j = [] := by by_contra c; exact hj ((mem j).mpr c)
      have ij : occ[p] ≠ j := fun c => hj (c ▸ List.getElem_mem hp)
      have e : occ.idxOf occ[p] = p := nd.idxOf_getElem p hp
      have row : ∀ {β : Type} (S : ι → List β), (occ.insertIdx (p + 1) j).map (doCut occ[p] j k S) = (Step.cut p k).rearrange (occ.map S) := fun S => by
        have := row_set nd (i := occ[p]) S ((S occ[p]).take k)
        rw [e] at this
        rw [List.map_insertIdx, doCut, update_of_ne ij.symm, update_self, update_comm ij.symm, row_away hj, Step.rearrange, row_at hp, this]
      have ok' : (Step.cut p k).Ok cap ((occ.map D).map List.length) := by
        rw [List.map_map]; exact ⟨k0, by have := len_at hp D; simp only [Function.comp_def]; rw [this]; exact kl⟩
      have sizes := Step.sizes_eq _ _ ok'
      rw [← row, List.map_map, List.map_map] at sizes
      obtain ⟨as, occ', legal, seats', ends, passes, cuts, law⟩ := ih (occ := occ.insertIdx (p + 1) j) (D := doCut occ[p] j k D)
        ⟨(List.perm_insertIdx j occ (by omega)).nodup_iff.mpr (List.nodup_cons.mpr ⟨hj, nd⟩), fun i => by
          rw [List.mem_insertIdx (by omega), doCut]
          by_cases c : i = occ[p]
          · subst c; rw [update_self, ← List.length_pos_iff, List.length_take]; simp; omega
          · rw [update_of_ne c]
            by_cases c' : i = j
            · subst c'; rw [update_self, ← List.length_pos_iff, List.length_drop]; simp; omega
            · rw [update_of_ne c', ← mem]; simp [c']⟩
        (by rw [List.length_insertIdx_of_le_length (by omega)]; omega) (by simp only [Function.comp_def] at sizes; rw [sizes]; exact ok)
      refine ⟨.cut occ[p] j k :: as, occ', ⟨⟨ij, dj, k0, kl⟩, legal⟩, seats', ends, ?_, ?_, fun S g f len h => ?_⟩
      · simp only [Script.total, Action.view, passes, Action.passCount, Steps.riffles]; omega
      · simp only [Script.total, Action.view, cuts, Action.cutCount, Steps.cuts]
      · change as.expect g (doCut occ[p] j k S) = Steps.expect st f ((Step.cut p k).rearrange (occ.map S))
        rw [← row]
        refine law _ g f (fun i => ?_) h
        simp only [doCut, update_apply]
        split_ifs <;> simp [len]
    | move p q =>
      obtain ⟨hp, hq⟩ := can
      simp only [List.length_map] at hp hq
      have row : ∀ {β : Type} (S : ι → List β), ((occ.eraseIdx p).insertIdx q occ[p]).map S = (Step.move p q).rearrange (occ.map S) := fun S => by
        rw [List.map_insertIdx, ← List.eraseIdx_map, Step.rearrange, row_at hp]
      have len' : (occ.eraseIdx p).length = occ.length - 1 := List.length_eraseIdx_of_lt hp
      have perm : ((occ.eraseIdx p).insertIdx q occ[p]).Perm occ :=
        (List.perm_insertIdx _ _ (by omega)).trans (List.getElem_cons_eraseIdx_perm hp)
      have sizes := Step.sizes_eq (cap := cap) (.move p q) (occ.map D) ⟨by simpa using hp, by simpa using hq⟩
      rw [← row, List.map_map, List.map_map] at sizes
      obtain ⟨as, occ', legal, seats', ends, passes, cuts, law⟩ := ih (occ := (occ.eraseIdx p).insertIdx q occ[p]) (D := D)
        ⟨perm.nodup_iff.mpr nd, fun i => perm.mem_iff.trans (mem i)⟩ (by rw [perm.length_eq]; omega)
        (by simp only [Function.comp_def] at sizes; rw [sizes]; exact ok)
      refine ⟨as, occ', legal, seats', ends, passes, cuts, fun S g f len h => ?_⟩
      change _ = Steps.expect st f ((Step.move p q).rearrange (occ.map S))
      rw [← row]
      exact law S g f len h
    | stack p q =>
      obtain ⟨near, hp, hq⟩ := can
      simp only [List.length_map] at hp hq
      have pq : p ≠ q := by omega
      have ij : occ[p] ≠ occ[q] := fun c => pq ((nd.getElem_inj_iff).mp c)
      have e : occ.idxOf occ[p] = p := nd.idxOf_getElem p hp
      have e' : occ.idxOf occ[q] = q := nd.idxOf_getElem q hq
      have er : occ.eraseIdx q = occ.erase occ[q] := (List.erase_eq_eraseIdx_of_idxOf e').symm
      have row : ∀ {β : Type} (S : ι → List β), (occ.eraseIdx q).map (doStack occ[p] occ[q] S) = (Step.stack p q).rearrange (occ.map S) := fun S => by
        have := row_set nd (i := occ[p]) S (S occ[p] ++ S occ[q])
        rw [e] at this
        rw [Step.rearrange, row_at hp, row_at hq, this, List.eraseIdx_map, doStack, row_away (by rw [er]; exact nd.not_mem_erase)]
      have sizes := Step.sizes_eq (cap := cap) (.stack p q) (occ.map D) ⟨near, by simpa using hp, by simpa using hq⟩
      rw [← row, List.map_map, List.map_map] at sizes
      have di : D occ[p] ≠ [] := (mem _).mp (List.getElem_mem hp)
      have dj : D occ[q] ≠ [] := (mem _).mp (List.getElem_mem hq)
      obtain ⟨as, occ', legal, seats', ends, passes, cuts, law⟩ := ih (occ := occ.eraseIdx q) (D := doStack occ[p] occ[q] D)
        ⟨nd.eraseIdx _, fun i => by
          rw [er, nd.mem_erase_iff, doStack]
          by_cases c : i = occ[q]
          · subst c; simp
          · rw [update_of_ne c]
            by_cases c' : i = occ[p]
            · subst c'; simp [di, ij]
            · rw [update_of_ne c', ← mem]; simp [c]⟩
        (by rw [List.length_eraseIdx_of_lt hq]; omega) (by simp only [Function.comp_def] at sizes; rw [sizes]; exact ok)
      refine ⟨.stack occ[p] occ[q] :: as, occ', ⟨⟨ij, di, dj⟩, legal⟩, seats', ends, ?_, ?_, fun S g f len h => ?_⟩
      · simp only [Script.total, Action.view, passes, Action.passCount, Steps.riffles]; omega
      · simp only [Script.total, Action.view, cuts, Action.cutCount, Steps.cuts]; omega
      · change as.expect g (doStack occ[p] occ[q] S) = Steps.expect st f ((Step.stack p q).rearrange (occ.map S))
        rw [← row]
        refine law _ g f (fun i => ?_) h
        simp only [doStack, update_apply]
        split_ifs <;> simp [len]

/-! ### A whole deck -/

lemma fairChance_eq {n : ℕ} (E : Set (List ℕ)) [DecidablePred (· ∈ E)] : fairChance n E = share n (· ∈ E) := by
  rw [fairChance, share, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **A list of steps as a script**: legal, with as many riffles and cuts, and with the same law. -/
theorem Steps.as_script {cap n : ℕ} {st : Steps} (hn : 0 < n) (ok : st.Ok cap [n] [n]) :
    ∃ (as : Script (Fin (st.length + 1))) (r' : Fin (st.length + 1)), as.Plays cap n 0 r' ∧
      as.total Action.passCount (newView n 0) = st.riffles ∧ as.total Action.cutCount (newView n 0) = st.cuts ∧ as.tv n 0 r' = st.tv n ∧
      ∀ (E : Set (List ℕ)) [DecidablePred (· ∈ E)], as.chance n 0 r' (· ∈ E) = st.chance (List.range n) E := by
  have mem : ∀ i : Fin (st.length + 1), i ∈ [0] ↔ newView n 0 i ≠ [] := fun i => by
    by_cases e : i = 0
    · subst e; simp [onePile]; omega
    · simp [onePile, e]
  obtain ⟨as, occ', legal, ⟨nd, mem'⟩, ends, passes, cuts, law⟩ := row_is_script (cap := cap) (s' := [n]) st (occ := [(0 : Fin (st.length + 1))])
    (D := newView n 0) ⟨List.nodup_singleton _, mem⟩ (by simp; omega) (by simpa [onePile] using ok)
  obtain ⟨r', rfl⟩ : ∃ r', occ' = [r'] := List.length_eq_one_iff.mp (by simpa using congrArg List.length ends)
  have empty : ∀ i ≠ r', as.view (newView n 0) i = [] := fun i hi => by
    by_contra c; exact hi (List.mem_singleton.mp ((mem' i).mpr c))
  have play : as.Plays cap n 0 r' := ⟨legal, empty⟩
  have lens : ∀ i, (newDeck n (0 : Fin (st.length + 1)) i).length = (newView n 0 i).length := fun i => by
    by_cases e : i = 0
    · subst e; simp [onePile]
    · simp [onePile, e]
  have start : [List.range n] = [(0 : Fin (st.length + 1))].map (newDeck n 0) := by simp [onePile]
  refine ⟨as, r', play, passes, cuts, ?_, fun E _ => ?_⟩
  · unfold Steps.tv Script.tv
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    rw [start]
    refine law _ _ _ lens fun S' len => ?_
    have same : S' = onePile r' (deck σ) ↔ [r'].map S' = [deck σ] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨fun e => by rw [e]; simp [onePile], fun e => funext fun i => ?_⟩
      by_cases c : i = r'
      · subst c; simp [onePile, e]
      · rw [onePile, update_of_ne c]
        exact List.length_eq_zero_iff.mp (by rw [len, empty i c]; rfl)
    by_cases c : S' = onePile r' (deck σ)
    · rw [ite_eq_left c, ite_eq_left (same.mp c)]
    · rw [ite_eq_right c, ite_eq_right (mt same.mpr c)]
  · rw [Script.chance, Steps.chance, start]
    refine law _ _ _ lens fun S' len => ?_
    simp [Set.indicator_apply]

/-- In terms of sums over all orders: `near` says that the total variation distance is at most `ε`. -/
theorem shuffles_iff {hand n : ℕ} {ε : ℝ} {st : Steps} (hn : 0 < n) : Shuffles hand n ε st ↔ st.Ok hand [n] [n] ∧ st.tv n ≤ ε := by
  classical
  refine ⟨fun h => ⟨h.ok, ?_⟩, fun h => ⟨h.1, fun E => ?_⟩⟩
  · obtain ⟨as, r', play, -, -, tv, law⟩ := Steps.as_script hn h.ok
    rw [← tv]
    refine play.tv_le fun E _ => ?_
    have a := (abs_le.mp (h.near {l | E l})).1
    rw [← law, fairChance_eq] at a
    change -ε ≤ as.chance n 0 r' E - share n E at a
    unfold Script.chance share at a
    linarith
  · obtain ⟨as, r', play, -, -, tv, law⟩ := Steps.as_script hn h.1
    rw [← law, fairChance_eq]
    exact (play.fair (· ∈ E)).trans (tv ▸ h.2)

/-- What holds for every legal script holds for every list of steps, with its riffles and cuts. -/
theorem Shuffles.script {hand n : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) (hn : 0 < n) :
    ∃ (as : Script (Fin (st.length + 1))) (r' : Fin (st.length + 1)), as.Plays hand n 0 r' ∧ as.tv n 0 r' ≤ ε ∧
      as.total Action.passCount (newView n 0) = st.riffles ∧ as.total Action.cutCount (newView n 0) = st.cuts := by
  obtain ⟨as, r', play, passes, cuts, tv, -⟩ := Steps.as_script hn h.ok
  exact ⟨as, r', play, tv ▸ ((shuffles_iff hn).mp h).2, passes, cuts⟩

theorem Steps.Works.shuffles {hand n : ℕ} {ε U : ℚ} {P : Profile} {st : Steps} (h : st.Works hand n ε P U) (hn : 0 < n) :
    Shuffles hand n ε st := (shuffles_iff hn).mpr ⟨h.ok, h.close⟩

lemma Shuffles.cast {hand n : ℕ} {ε : ℚ} {δ : ℝ} {st : Steps} (h : Shuffles hand n ε st) (e : (ε : ℝ) = δ) : Shuffles hand n δ st := e ▸ h

lemma le_of_cast {p q : ℚ} {δ : ℝ} (h : (p : ℝ) ≤ δ) (e : δ = q) : p ≤ q := Rat.cast_le.mp (h.trans e.le)

/-! ### Time -/

/-- At constant prices only the riffles, cuts, stacks and carries count, and there are as many stacks as cuts. -/
lemma Steps.cost_ge {cap : ℕ} {s' : List ℕ} {ρ x y c : ℚ} (c0 : 0 ≤ c) (st : Steps) : ∀ {s : List ℕ}, st.Ok cap s' s →
    ρ * st.riffles + (x + y) * st.cuts ≤ st.cost (constant ρ x y c) s + y * (s'.length - s.length) := by
  induction st with
  | nil => rintro s rfl; simp [Steps.riffles, Steps.cuts, Steps.cost]
  | cons a st ih =>
    rintro s ⟨can, ok⟩
    have := ih ok
    cases a with
    | riffle p r => simp only [Steps.riffles, Steps.cuts, Steps.cost, Step.cost, Step.sizes, constant] at this ⊢; push_cast; linarith
    | cut p k =>
      have hp : p < s.length := by
        by_contra c
        have := can.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp c)] at this
        simp at this
      have l : ((Step.cut p k).sizes s).length = s.length + 1 := by
        rw [Step.sizes, List.length_insertIdx_of_le_length (by simp; omega), List.length_set]
      rw [l] at this
      simp only [Steps.riffles, Steps.cuts, Steps.cost, Step.cost, constant] at this ⊢
      push_cast at this ⊢; linarith
    | move p q =>
      have l : ((Step.move p q).sizes s).length = s.length := by
        have := can.1; have := can.2
        have e : (s.eraseIdx p).length = s.length - 1 := List.length_eraseIdx_of_lt can.1
        rw [Step.sizes, List.length_insertIdx_of_le_length (by omega), e]; omega
      rw [l] at this
      simp only [Steps.riffles, Steps.cuts, Steps.cost, Step.cost, constant] at this ⊢
      linarith
    | stack p q =>
      have l : (((Step.stack p q).sizes s).length : ℚ) = s.length - 1 := by
        have := can.2.2
        rw [Step.sizes, List.length_eraseIdx_of_lt (by simpa using this), List.length_set, Nat.cast_sub (by omega)]; simp
      rw [l] at this
      simp only [Steps.riffles, Steps.cuts, Steps.cost, Step.cost, constant] at this ⊢
      linarith

/-- The time is at least that of the riffles, the cuts and as many stacks. -/
lemma Shuffles.cost_ge {hand n : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) {ρ x y c : ℚ} (c0 : 0 ≤ c) :
    ρ * st.riffles + (x + y) * st.cuts ≤ st.cost (constant ρ x y c) [n] := by simpa using Steps.cost_ge c0 st h.ok

/-- **A minimum for all scripts is one for all lists of steps.**  Carrying may cost anything. -/
theorem AtLeast.steps {hand n : ℕ} {ε ρ x y c L : ℚ} {st : Steps} (h : AtLeast hand n ε (constant ρ x y 0) L) (hn : 0 < n) (c0 : 0 ≤ c)
    (hs : Shuffles hand n ε st) : L ≤ st.cost (constant ρ x y c) [n] := by
  obtain ⟨as, r', play, tv, passes, cuts⟩ := hs.script hn
  have t := h _ as 0 r' play tv
  rw [Script.time, time_constant, play.stacks_eq hn, passes, cuts] at t
  have := hs.cost_ge (ρ := ρ) (x := x) (y := y) c0
  linarith

/-! ### The printed steps of a script -/

lemma Action.expand_say {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι] (a : Action ι) (occ : List ι) : (a.say occ).expand = a.say occ := by
  cases a <;> simp only [Action.say] <;> (try split_ifs) <;> rfl

lemma Script.expand_say {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι] (as : Script ι) : ∀ occ : List ι, (as.say occ).expand = as.say occ := by
  induction as with
  | nil => exact fun _ => rfl
  | cons a as ih => exact fun occ => (List.flatMap_append ..).trans (congrArg₂ _ (a.expand_say occ) (ih _))

/-- An entry of the catalogue, as a list of steps. -/
theorem Entry.Good.steps {e : Entry} (g : e.Good) {hand : ℕ} {ε : ℚ} {P : Profile} {U : ℚ} (hn : 0 < e.cards) (hε : e.ε ≤ ε)
    (ends : e.plan.seats [0] = [0]) (ok : (e.plan.say [0]).Ok hand [e.cards] [e.cards]) (cost : (e.plan.say [0]).cost P [e.cards] = U) :
    ∃ st, Shuffles hand e.cards ε st ∧ st.cost P [e.cards] = U :=
  ⟨_, (g.works hn hε (Script.expand_say _ _).symm ends ok cost).shuffles hn, cost⟩

/-! ### Fillers, and the order at the start -/

/-- **Fillers do no harm**: number the real cards below `m`, skip all others when they are drawn. -/
theorem Shuffles.fillers {hand n m : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) (hm : m ≤ n) (E : Set (List ℕ)) :
    |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ ε := by
  classical
  have e : fairChance n {l | l.filter (· < m) ∈ E} = fairChance m E := by
    rw [fairChance_eq, fairChance_eq, ← share_filled hm (· ∈ E)]; rfl
  rw [← e]; exact h.near _

lemma merge_map {α β : Type*} (φ : α → β) (w : List Bool) : ∀ x y : List α, merge w (x.map φ) (y.map φ) = (merge w x y).map φ := by
  induction w with
  | nil => intro x y; simp [merge]
  | cons b w ih =>
    intro x y
    cases b
    · cases x with
      | nil => simp [merge]
      | cons a x => simp [merge, ← ih]
    · cases y with
      | nil => simp [merge]
      | cons a y => simp [merge, ← ih]

lemma Step.rearrange_map {α β : Type*} (φ : α → β) (a : Step) (R : List (List α)) :
    a.rearrange (R.map (List.map φ)) = (a.rearrange R).map (List.map φ) := by
  have get : ∀ p, (R.map (List.map φ)).getD p [] = (R.getD p []).map φ := fun p => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases R[p]? <;> rfl
  cases a <;> simp only [Step.rearrange, get, List.map_insertIdx, List.map_set, ← List.eraseIdx_map, List.map_take, List.map_drop, List.map_append]

/-- The steps do not look at the cards. -/
lemma Steps.expect_map (φ : ℕ → ℕ) (st : Steps) : ∀ (f : List (List ℕ) → ℝ) (R : List (List ℕ)),
    st.expect f (R.map (List.map φ)) = st.expect (fun R => f (R.map (List.map φ))) R := by
  have get : ∀ p (R : List (List ℕ)), (R.map (List.map φ)).getD p [] = (R.getD p []).map φ := fun p R => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases R[p]? <;> rfl
  have once : ∀ p (f : List (List ℕ) → ℝ), (fun R => Step.once p f (R.map (List.map φ))) = Step.once p fun R => f (R.map (List.map φ)) := fun p f => by
    funext R
    simp only [Step.once_eq_coin, get, List.length_map]
    refine coin_congr fun w _ => ?_
    rw [List.map_set, HumanTime.riffle, HumanTime.riffle, ← merge_map, List.map_take, List.map_drop]
  induction st with
  | nil => exact fun _ _ => rfl
  | cons a st ih =>
    intro f R
    have ih : (fun R => Steps.expect st f (R.map (List.map φ))) = Steps.expect st fun R => f (R.map (List.map φ)) := funext (ih f)
    cases a with
    | riffle p r =>
      simp only [Steps.expect, Step.expect, ← ih]
      generalize Steps.expect st f = F
      induction r generalizing F with
      | zero => rfl
      | succ r step => rw [iterate_succ_apply, iterate_succ_apply, step, once]
    | cut p k => simp only [Steps.expect, Step.expect, ← ih, Step.rearrange_map]
    | move p q => simp only [Steps.expect, Step.expect, ← ih, Step.rearrange_map]
    | stack p q => simp only [Steps.expect, Step.expect, ← ih, Step.rearrange_map]

/-- **It does not matter how the deck was sorted at the start.** -/
theorem Shuffles.any_start {hand n : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) (ρ : Equiv.Perm (Fin n)) (E : Set (List ℕ)) :
    |st.chance (deck ρ) E - fairChance n E| ≤ ε := by
  classical
  have one : deck (1 : Equiv.Perm (Fin n)) = List.range n := List.ext_getElem (by simp [deck]) (by simp [deck])
  have mul : ∀ σ : Equiv.Perm (Fin n), deck (ρ * σ) = (deck σ).map (rename ρ) := fun σ => by
    simp only [deck, List.map_ofFn]
    congr 1; funext k
    simp [rename]
  have start : st.chance (deck ρ) E = st.chance (List.range n) {l | l.map (rename ρ) ∈ E} := by
    have := st.expect_map (rename ρ) ({R | R.flatten ∈ E}.indicator 1) [List.range n]
    rw [← one, List.map_singleton, deck_rename] at this
    rw [Steps.chance, this, Steps.chance, ← one]
    congr 1; funext R
    simp [Set.indicator_apply, List.map_flatten]
  have fair : fairChance n {l | l.map (rename ρ) ∈ E} = fairChance n E := by
    rw [fairChance, fairChance]
    congr 2
    exact Nat.card_congr ((Equiv.mulLeft ρ).subtypeEquiv fun σ => by rw [Equiv.coe_mulLeft, mul]; rfl)
  rw [start, ← fair]; exact h.near _

end Shufflemath.HumanTime
