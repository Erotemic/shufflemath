module

public import Shufflemath.HumanTime.Script

@[expose] public section

/-!
# The steps a person follows

A `Script` names slots.  A person sees a row of piles and counts along it, and so does the planner: `Step` is what it prints, piles
numbered from 0 at the left.  `Steps.expect` is what the steps do to the row, `Steps.Ok` and `Steps.cost` need only the sizes of the piles.
`say` translates a script, and `say_expect` proves that the row then has the law of the script.
-/

namespace Shufflemath.HumanTime

open Function

inductive Step
  /-- Riffle pile `p`, `r` times. -/
  | riffle (p r : ℕ)
  /-- Keep the top `k` cards of pile `p`; the rest becomes the pile next to it. -/
  | cut (p k : ℕ)
  /-- Take pile `p` out of the row and put it back as pile `q`. -/
  | move (p q : ℕ)
  /-- Put pile `q` under pile `p`, its neighbour. -/
  | stack (p q : ℕ)
  deriving DecidableEq

namespace Step

variable {α : Type*}

/-- What a step without chance does to the row. -/
def rearrange : Step → List (List α) → List (List α)
  | riffle _ _, R => R
  | cut p k, R => (R.set p ((R.getD p []).take k)).insertIdx (p + 1) ((R.getD p []).drop k)
  | move p q, R => (R.eraseIdx p).insertIdx q (R.getD p [])
  | stack p q, R => (R.set p (R.getD p [] ++ R.getD q [])).eraseIdx q

/-- Expected value of `f` after one riffle of pile `p`. -/
noncomputable def once (p : ℕ) (f : List (List ℕ) → ℝ) (R : List (List ℕ)) : ℝ :=
  coin (R.getD p []).length fun w => f (R.set p (HumanTime.riffle w (R.getD p [])))

/-- Expected value of `f` after a step. -/
noncomputable def expect : Step → (List (List ℕ) → ℝ) → List (List ℕ) → ℝ
  | riffle p r, f => (once p)^[r] f
  | s, f => fun R => f (s.rearrange R)

/-- The sizes of the piles after a step. -/
def sizes : Step → List ℕ → List ℕ
  | riffle _ _, s => s
  | cut p k, s => (s.set p k).insertIdx (p + 1) (s.getD p 0 - k)
  | move p q, s => (s.eraseIdx p).insertIdx q (s.getD p 0)
  | stack p q, s => (s.set p (s.getD p 0 + s.getD q 0)).eraseIdx q

/-- A step can be done, with at most `cap` cards in a riffle. -/
def Ok (cap : ℕ) : Step → List ℕ → Prop
  | riffle p _, s => 2 ≤ s.getD p 0 ∧ s.getD p 0 ≤ cap
  | cut p k, s => 0 < k ∧ k < s.getD p 0
  | move p q, s => p < s.length ∧ q < s.length
  | stack p q, s => (q = p + 1 ∨ p = q + 1) ∧ p < s.length ∧ q < s.length

instance (cap : ℕ) : ∀ (a : Step) (s : List ℕ), Decidable (a.Ok cap s)
  | riffle _ _, _ | cut _ _, _ | move _ _, _ | stack _ _, _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Seconds. -/
def cost (P : Profile) : Step → List ℕ → ℚ
  | riffle p r, s => r * P.riffle (s.getD p 0)
  | cut p k, s => P.cut (s.getD p 0) k
  | move p _, s => P.move (s.getD p 0)
  | stack p q, s => P.stack (s.getD p 0) (s.getD q 0)

/-- The sizes are those of the row. -/
lemma sizes_eq {cap : ℕ} (a : Step) (R : List (List α)) (h : a.Ok cap (R.map List.length)) :
    (a.rearrange R).map List.length = a.sizes (R.map List.length) := by
  have get : ∀ p, (R.map List.length).getD p 0 = (R.getD p []).length := fun p => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases R[p]? <;> rfl
  cases a with
  | riffle p r => rfl
  | cut p k =>
    have := h.2
    rw [get] at this
    simp only [rearrange, sizes, List.map_insertIdx, List.map_set, get, List.length_take, List.length_drop, min_eq_left this.le]
  | move p q => simp only [rearrange, sizes, List.map_insertIdx, ← List.eraseIdx_map, get]
  | stack p q => simp only [rearrange, sizes, ← List.eraseIdx_map, List.map_set, get, List.length_append]

end Step

abbrev Steps := List Step

namespace Steps

noncomputable def expect : Steps → (List (List ℕ) → ℝ) → List (List ℕ) → ℝ
  | [], f => f
  | a :: as, f => a.expect (expect as f)

/-- All steps can be done and leave the sizes `s'`. -/
def Ok (cap : ℕ) (s' : List ℕ) : Steps → List ℕ → Prop
  | [], s => s = s'
  | a :: as, s => a.Ok cap s ∧ Ok cap s' as (a.sizes s)

instance decidableOk (cap : ℕ) (s' : List ℕ) : ∀ (as : Steps) (s : List ℕ), Decidable (Ok cap s' as s)
  | [], _ => inferInstanceAs (Decidable (_ = _))
  | _ :: as, _ => have := decidableOk cap s' as; inferInstanceAs (Decidable (_ ∧ _))

def cost (P : Profile) : Steps → List ℕ → ℚ
  | [], _ => 0
  | a :: as, s => a.cost P s + cost P as (a.sizes s)

/-- Total variation distance of the deck from uniform, if the steps start with a new deck as the only pile. -/
noncomputable def tv (n : ℕ) (as : Steps) : ℝ :=
  open Classical in
  (∑ σ : Equiv.Perm (Fin n), |as.expect (fun R => if R = [deck σ] then 1 else 0) [List.range n] - 1 / n.factorial|) / 2

/-- Riffles one at a time. -/
def expand (as : Steps) : Steps := as.flatMap fun
  | .riffle p r => List.replicate r (.riffle p 1)
  | a => [a]

lemma expect_append (as bs : Steps) (f : List (List ℕ) → ℝ) : expect (as ++ bs) f = expect as (expect bs f) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [expect, ih]

lemma expect_expand (as : Steps) (f : List (List ℕ) → ℝ) : expect (expand as) f = expect as f := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have e : expand (a :: as) = expand [a] ++ expand as := by simp [expand]
    rw [e, expect_append, ih]
    cases a with
    | riffle p r =>
      simp only [expand, List.flatMap_cons, List.flatMap_nil, List.append_nil, expect, Step.expect]
      clear e ih
      induction r with
      | zero => rfl
      | succ r ih => rw [List.replicate_succ, iterate_succ_apply', ← ih]; rfl
    | _ => rfl

end Steps

/-! ### From slots to a row -/

section Say

variable {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι]

/-- The occupied slots after an action, from left to right. -/
def Action.seats : Action ι → List ι → List ι
  | riffle _, occ => occ
  | cut _ j _, occ => occ.insertIdx (occ.countP (· < j)) j
  | stack _ j, occ => occ.eraseIdx (occ.idxOf j)

/-- An action in terms of the row of occupied slots.  Piles that are not neighbours are brought together first. -/
def Action.say : Action ι → List ι → Steps
  | riffle i, occ => [.riffle (occ.idxOf i) 1]
  | cut i j k, occ =>
    let p := occ.idxOf i
    let q := occ.countP (· < j)
    .cut p k :: if q = p + 1 then [] else [.move (p + 1) q]
  | stack i j, occ =>
    let p := occ.idxOf i
    let q := occ.idxOf j
    if q = p + 1 ∨ p = q + 1 then [.stack p q] else if p < q then [.move q (p + 1), .stack p (p + 1)] else [.move q p, .stack (p - 1) p]

namespace Script

def seats : Script ι → List ι → List ι
  | [], occ => occ
  | a :: as, occ => seats as (a.seats occ)

def say : Script ι → List ι → Steps
  | [], _ => []
  | a :: as, occ => a.say occ ++ say as (a.seats occ)

end Script

omit [LT ι] [DecidableLT ι] in
lemma row_get {α : Type*} {occ : List ι} {i : ι} (h : i ∈ occ) (S : ι → List α) : (occ.map S).getD (occ.idxOf i) [] = S i := by
  have lt := List.idxOf_lt_length_iff.mpr h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]

omit [LT ι] [DecidableLT ι] in
lemma row_set {α : Type*} {occ : List ι} (nd : occ.Nodup) {i : ι} (S : ι → List α) (l : List α) :
    (occ.map S).set (occ.idxOf i) l = occ.map (update S i l) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have hk : k < occ.length := by simpa using h2
  rw [List.getElem_set, List.getElem_map, List.getElem_map]
  by_cases e : occ.idxOf i = k
  · subst e; simp
  · rw [ite_eq_right e, update_of_ne]
    intro c; exact e (by rw [← c]; exact nd.idxOf_getElem k hk)

omit [LT ι] [DecidableLT ι] in
lemma row_away {α : Type*} {occ : List ι} {j : ι} (h : j ∉ occ) (S : ι → List α) (l : List α) : occ.map (update S j l) = occ.map S :=
  List.map_congr_left fun x hx => update_of_ne (fun c : x = j => h (by rw [← c]; exact hx)) _ _

lemma set_erase {α : Type*} (R : List α) {p q : ℕ} (pq : p ≠ q) (v : α) :
    (R.set p v).eraseIdx q = (R.eraseIdx q).set (if q < p then p - 1 else p) v := by
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_eraseIdx, List.getElem?_set, List.length_eraseIdx]
  split_ifs <;> first | rfl | omega

/-- Bring pile `q` next to pile `p`, below it. -/
lemma bring {α : Type*} (R : List (List α)) {p q p' : ℕ} (pq : p ≠ q) (hp : p < R.length) (hq : q < R.length) (e : p' = if q < p then p - 1 else p) :
    Step.rearrange (.stack p' (p' + 1)) (Step.rearrange (.move q (p' + 1)) R) = Step.rearrange (.stack p q) R := by
  have len : (R.eraseIdx q).length = R.length - 1 := List.length_eraseIdx_of_lt hq
  have lt : p' < (R.eraseIdx q).length := by rw [len, e]; split_ifs <;> omega
  have a : ((R.eraseIdx q).insertIdx (p' + 1) (R.getD q [])).getD p' [] = R.getD p [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_insertIdx_of_lt (Nat.lt_succ_self _), List.getElem?_eraseIdx, List.getD_eq_getElem?_getD, e]
    split_ifs <;> first | rfl | omega | (congr 2; omega)
  have b : ((R.eraseIdx q).insertIdx (p' + 1) (R.getD q [])).getD (p' + 1) [] = R.getD q [] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_insertIdx_self, ite_eq_left (by omega)]; rfl
  simp only [Step.rearrange]
  rw [a, b, set_erase _ (by omega), List.eraseIdx_insertIdx_self, set_erase _ pq, ← e, ite_eq_right (by omega)]

/-- **The steps have the law of the script.** -/
theorem say_expect {cap : ℕ} (as : Script ι) : ∀ {D : ι → List (Option ℕ)} {S : ι → List ℕ} {occ : List ι} {g : (ι → List ℕ) → ℝ}
    {f : List (List ℕ) → ℝ}, as.Legal cap D → (∀ i, (S i).length = (D i).length) → occ.Nodup → (∀ i, i ∈ occ ↔ S i ≠ []) →
      (∀ S' : ι → List ℕ, (∀ i, (S' i).length = (as.view D i).length) → g S' = f ((as.seats occ).map S')) →
        as.expect g S = (as.say occ).expect f (occ.map S) := by
  induction as with
  | nil => exact fun _ len _ _ h => h _ len
  | cons a as ih =>
    intro D S occ g f legal len nd mem h
    obtain ⟨ok, legal⟩ := legal
    rw [Script.say, Steps.expect_append, Script.expect]
    have some : ∀ {i}, D i ≠ [] → i ∈ occ := fun {i} c => (mem i).mpr fun e => c (List.length_eq_zero_iff.mp (by rw [← len, e]; rfl))
    cases a with
    | riffle i =>
      obtain ⟨two, -⟩ := ok
      have hi : i ∈ occ := some fun e => by rw [e] at two; simp at two
      change coin _ _ = Step.once _ _ _
      rw [Step.once, row_get hi]
      refine coin_congr fun w hw => ?_
      rw [row_set nd]
      refine ih legal (fun x => ?_) nd (fun x => ?_) h
      · by_cases e : x = i
        · subst e; simp only [Action.view, update_self, length_riffle hw, List.length_replicate, len]
        · simp only [Action.view, update_of_ne e, len]
      · by_cases e : x = i
        · subst e
          simp only [Action.seats, update_self, hi, true_iff]
          intro c
          have := length_riffle hw
          rw [c, len] at this
          simp at this
          omega
        · rw [update_of_ne e]; exact mem x
    | cut i j k =>
      obtain ⟨ij, dj, k0, kl⟩ := ok
      have hi : i ∈ occ := some fun e => by rw [e] at kl; simp at kl
      have hj : j ∉ occ := fun c => (mem j).mp c (List.length_eq_zero_iff.mp (by rw [len, dj]; rfl))
      have ql : occ.countP (· < j) ≤ occ.length := List.countP_le_length
      have pl := List.idxOf_lt_length_iff.mpr hi
      have row : (occ.insertIdx (occ.countP (· < j)) j).map (doCut i j k S) =
          ((occ.map S).set (occ.idxOf i) ((S i).take k)).insertIdx (occ.countP (· < j)) ((S i).drop k) := by
        rw [List.map_insertIdx, doCut, update_of_ne ij.symm, update_self, row_set nd, update_comm ij.symm, row_away hj]
      have step : Steps.expect ((Action.cut i j k).say occ) (Steps.expect (Script.say as ((Action.cut i j k).seats occ)) f) (occ.map S) =
          Steps.expect (Script.say as ((Action.cut i j k).seats occ)) f (((Action.cut i j k).seats occ).map (doCut i j k S)) := by
        simp only [Action.seats, row]
        simp only [Action.say]
        split_ifs with e
        · simp only [Steps.expect, Step.expect, Step.rearrange, row_get hi, e]
        · simp only [Steps.expect, Step.expect, Step.rearrange, row_get hi]
          rw [List.eraseIdx_insertIdx_self, List.getD_eq_getElem?_getD (l := List.insertIdx _ _ _), List.getElem?_insertIdx_self,
            ite_eq_left (by simp; omega)]
          rfl
      rw [step]
      refine ih legal (fun x => ?_) ?_ (fun x => ?_) h
      · simp only [Action.view, doCut, update_apply]
        split_ifs <;> simp [len]
      · simp only [Action.seats]
        exact (List.perm_insertIdx j occ ql).nodup_iff.mpr (List.nodup_cons.mpr ⟨hj, nd⟩)
      · simp only [Action.seats, List.mem_insertIdx ql]
        have li := len i
        by_cases xi : x = i
        · subst xi
          simp only [doCut, update_self, hi, or_true, true_iff]
          exact fun c => by have := congrArg List.length c; simp only [List.length_take, List.length_nil] at this; omega
        by_cases xj : x = j
        · subst xj
          simp only [doCut, update_of_ne xi, update_self, true_or, true_iff]
          exact fun c => by have := congrArg List.length c; simp only [List.length_drop, List.length_nil] at this; omega
        · simp only [doCut, update_of_ne xi, update_of_ne xj, xj, false_or, mem]
    | stack i j =>
      obtain ⟨ij, di, dj⟩ := ok
      have hi := some di
      have hj := some dj
      have pl := List.idxOf_lt_length_iff.mpr hi
      have ql := List.idxOf_lt_length_iff.mpr hj
      have pq : occ.idxOf i ≠ occ.idxOf j := fun c => ij ((List.idxOf_inj hi).mp c)
      have er : occ.eraseIdx (occ.idxOf j) = occ.erase j := (List.erase_eq_eraseIdx_of_idxOf rfl).symm
      have row : (occ.eraseIdx (occ.idxOf j)).map (doStack i j S) = Step.rearrange (.stack (occ.idxOf i) (occ.idxOf j)) (occ.map S) := by
        simp only [Step.rearrange, row_get hi, row_get hj]
        rw [row_set nd, List.eraseIdx_map, doStack, row_away (by rw [er]; exact nd.not_mem_erase)]
      have step : Steps.expect ((Action.stack i j).say occ) (Steps.expect (Script.say as ((Action.stack i j).seats occ)) f) (occ.map S) =
          Steps.expect (Script.say as ((Action.stack i j).seats occ)) f (((Action.stack i j).seats occ).map (doStack i j S)) := by
        simp only [Action.seats, row]
        simp only [Action.say]
        split_ifs with e e'
        · rfl
        · rw [← bring (occ.map S) (p' := occ.idxOf i) pq (by simpa using pl) (by simpa using ql) (by rw [ite_eq_right (by omega)])]; rfl
        · have := bring (occ.map S) (p' := occ.idxOf i - 1) pq (by simpa using pl) (by simpa using ql) (by rw [ite_eq_left (by omega)])
          rw [show occ.idxOf i - 1 + 1 = occ.idxOf i by omega] at this
          rw [← this]; rfl
      rw [step]
      refine ih legal (fun x => ?_) ?_ (fun x => ?_) h
      · simp only [Action.view, doStack, update_apply]
        split_ifs <;> simp [len]
      · simp only [Action.seats]; exact nd.eraseIdx _
      · simp only [Action.seats, er, nd.mem_erase_iff]
        by_cases xj : x = j
        · subst xj; simp [doStack]
        by_cases xi : x = i
        · subst xi
          simp only [doStack, update_of_ne xj, update_self, ne_eq, xj, not_false_eq_true, hi, and_self, true_iff]
          exact fun c => (mem x).mp hi (List.append_eq_nil_iff.mp c).1
        · simp only [doStack, update_of_ne xi, update_of_ne xj, ne_eq, xj, not_false_eq_true, true_and, mem]

/-- So they are as close to uniform. -/
theorem Script.Plays.steps_tv {cap n : ℕ} {as : Script ι} {r r' : ι} (h : as.Plays cap n r r') (hn : 0 < n) {steps : Steps}
    (said : as.say [r] = steps.expand) (ends : as.seats [r] = [r']) : steps.tv n = as.tv n r r' := by
  unfold Steps.tv Script.tv
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  have start : [List.range n] = [r].map (newDeck n r) := by simp [onePile]
  rw [← Steps.expect_expand, ← said, start]
  refine (say_expect (cap := cap) as h.legal (fun i => ?_) (List.nodup_singleton r) (fun i => ?_) fun S' len => ?_).symm
  · by_cases e : i = r
    · subst e; simp [onePile]
    · simp [onePile, e]
  · by_cases e : i = r
    · subst e; simp [onePile]; omega
    · simp [onePile, e]
  · classical
    rw [ends]
    refine if_congr ?_ rfl rfl
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨fun e => by rw [e]; simp [onePile], fun e => funext fun i => ?_⟩
    by_cases c : i = r'
    · subst c; simp [onePile, e]
    · rw [onePile, update_of_ne c]
      exact List.length_eq_zero_iff.mp (by rw [len, h.ends i c]; rfl)

end Say

end Shufflemath.HumanTime
