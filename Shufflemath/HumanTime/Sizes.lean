module

public import Shufflemath.HumanTime.Layout

@[expose] public section

/-!
# Legality and time from pile sizes

Whether a script is legal and how long it takes depends only on the sizes of the piles.  So a
script `start, phase, route, phase, …, finish` is checked by running `start`, `finish` and one
route on sizes, however many phases there are (`deals_run`).
-/

namespace Shufflemath.HumanTime

open Function

variable {ι : Type*} [DecidableEq ι]

namespace Action

/-- Sizes of the piles after an action. -/
def after : Action ι → (ι → ℕ) → ι → ℕ
  | riffle _, s => s
  | cut i j k, s => update (update s j (s i - k)) i (min k (s i))
  | stack i j, s => update (update s i (s i + s j)) j 0

def Ok (cap : ℕ) : Action ι → (ι → ℕ) → Prop
  | riffle i, s => 2 ≤ s i ∧ s i ≤ cap
  | cut i j k, s => i ≠ j ∧ s j = 0 ∧ 0 < k ∧ k < s i
  | stack i j, s => i ≠ j ∧ s i ≠ 0 ∧ s j ≠ 0

instance (cap : ℕ) : ∀ (a : Action ι) (s : ι → ℕ), Decidable (a.Ok cap s)
  | riffle _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | cut _ _ _, _ => inferInstanceAs (Decidable (_ ∧ _))
  | stack _ _, _ => inferInstanceAs (Decidable (_ ∧ _))

def cost (P : Profile) : Action ι → (ι → ℕ) → ℚ
  | riffle i, s => P.riffle (s i)
  | cut i _ k, s => P.cut (s i) k
  | stack i j, s => P.stack (s i) (s j)

end Action

namespace Script

def after : Script ι → (ι → ℕ) → ι → ℕ
  | [], s => s
  | a :: as, s => after as (a.after s)

def Ok (cap : ℕ) : Script ι → (ι → ℕ) → Prop
  | [], _ => True
  | a :: as, s => a.Ok cap s ∧ Ok cap as (a.after s)

instance decidableOk (cap : ℕ) : ∀ (as : Script ι) (s : ι → ℕ), Decidable (as.Ok cap s)
  | [], _ => inferInstanceAs (Decidable True)
  | _ :: as, _ => have := decidableOk cap as; inferInstanceAs (Decidable (_ ∧ _))

def cost (P : Profile) : Script ι → (ι → ℕ) → ℚ
  | [], _ => 0
  | a :: as, s => a.cost P s + cost P as (a.after s)

/-- `as` is legal on sizes `s`, leaves sizes `s'` and takes `t` seconds. -/
structure Runs (cap : ℕ) (P : Profile) (as : Script ι) (s s' : ι → ℕ) (t : ℚ) : Prop where
  ok : as.Ok cap s
  after : as.after s = s'
  cost : as.cost P s = t

variable {cap : ℕ} {P : Profile} {as bs : Script ι} {s s' s'' : ι → ℕ} {t t' : ℚ}

lemma Runs.append (h : Runs cap P as s s' t) (h' : Runs cap P bs s' s'' t') :
    Runs cap P (as ++ bs) s s'' (t + t') := by
  induction as generalizing s t with
  | nil =>
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨h'.ok, h'.after, by rw [← h'.cost]; exact (zero_add _).symm⟩
  | cons a as ih =>
    obtain ⟨⟨o, o'⟩, e, c⟩ := h
    have := ih ⟨o', e, rfl⟩
    refine ⟨⟨o, this.ok⟩, this.after, ?_⟩
    rw [← c]
    change _ + Script.cost P (as ++ bs) _ = _ + Script.cost P as _ + _
    rw [this.cost, add_assoc]

lemma Runs.passes {i : ι} (h2 : 2 ≤ s i) (hcap : s i ≤ cap) (r : ℕ) :
    Runs cap P (List.replicate r (.riffle i)) s s (r * P.riffle (s i)) := by
  induction r with
  | zero => exact ⟨trivial, rfl, by simp [Script.cost]⟩
  | succ r ih =>
    refine ⟨⟨⟨h2, hcap⟩, ih.ok⟩, ih.after, ?_⟩
    change P.riffle (s i) + Script.cost P _ s = _
    rw [ih.cost]; push_cast; ring

/-- Sizes of the piles in a view. -/
def lens (D : ι → List (Option ℕ)) : ι → ℕ := fun x => (D x).length

lemma lens_view (a : Action ι) (D : ι → List (Option ℕ)) : lens (a.view D) = a.after (lens D) := by
  funext x
  cases a <;> simp only [lens, Action.view, Action.after, doCut, doStack, update_apply] <;>
    split_ifs <;> simp_all

lemma Runs.time (h : Runs cap P as s s' t) {D : ι → List (Option ℕ)} (hD : lens D = s) :
    as.Legal cap D ∧ lens (as.view D) = s' ∧ as.total (Action.price P) D = t := by
  induction as generalizing D s t with
  | nil => exact ⟨trivial, hD.trans h.after, h.cost⟩
  | cons a as ih =>
    subst hD
    obtain ⟨⟨o, o'⟩, e, c⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih ⟨o', e, rfl⟩ (lens_view a D)
    refine ⟨⟨?_, h1⟩, h2, ?_⟩
    · cases a <;> simpa [Action.Ok, Action.Legal, lens, List.length_eq_zero_iff] using o
    · rw [← c]
      change _ + total _ as _ = _ + Script.cost P as _
      rw [h3]
      cases a <;> rfl

end Script

/-- One pile of `N` cards in slot `a`. -/
def onlySize (a : ι) (N : ℕ) : ι → ℕ := update (fun _ => 0) a N

theorem Script.Runs.plays {cap N : ℕ} {P : Profile} {as : Script ι} {a b : ι} {t : ℚ} {s' : ι → ℕ}
    (h : Script.Runs cap P as (onlySize a N) s' t) (hs' : ∀ i ≠ b, s' i = 0) :
    as.Plays cap N a b ∧ as.time P N a = t := by
  obtain ⟨h1, h2, h3⟩ := h.time (D := newView N a) (by
    funext x; simp only [Script.lens, onlySize, onePile, update_apply]; split_ifs <;> simp)
  exact ⟨⟨h1, fun i hi => List.length_eq_zero_iff.mp ((congrFun h2 i).trans (hs' i hi))⟩, h3⟩

section Deals

variable {p cap m : ℕ} {P : Profile} {slot : Fin p → ι} {s s' : ι → ℕ} {route finish : Script ι}
  {c c' : ℚ}

lemma sweep_runs (h : ∀ u, s (slot u) = m) (m2 : 2 ≤ m) (hm : m ≤ cap) (r : Fin p → ℕ)
    (us : List (Fin p)) :
    Script.Runs cap P (sweepScript slot r us) s s ((us.map r).sum * P.riffle m) := by
  induction us with
  | nil =>
    change Script.Runs cap P [] s s _
    exact ⟨trivial, rfl, by simp [Script.cost]⟩
  | cons u us ih =>
    have := (Script.Runs.passes (P := P) (i := slot u) (by rw [h u]; exact m2)
      (by rw [h u]; exact hm) (r u)).append ih
    rw [h u, ← add_mul] at this
    rw [sweepScript, List.flatMap_cons, List.map_cons, List.sum_cons, Nat.cast_add]
    exact this

theorem deals_run (h : ∀ u, s (slot u) = m) (m2 : 2 ≤ m) (hm : m ≤ cap)
    (hr : Script.Runs cap P route s s c) (hf : Script.Runs cap P finish s s' c')
    (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) :
    Script.Runs cap P (deals slot route finish r rs) s s'
      (((r :: rs).map fun r => ∑ u, r u).sum * P.riffle m + rs.length * c + c') := by
  have sum : ∀ r : Fin p → ℕ, ((List.finRange p).map r).sum = ∑ u, r u := fun r =>
    (Fin.sum_univ_def r).symm
  induction rs generalizing r with
  | nil =>
    have := (sweep_runs (P := P) h m2 hm r (List.finRange p)).append hf
    rw [sum] at this
    simpa [deals] using this
  | cons r' rs ih =>
    have := (sweep_runs (P := P) h m2 hm r (List.finRange p)).append (hr.append (ih r'))
    rw [sum] at this
    refine ⟨this.ok, this.after, this.cost.trans ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast; ring

end Deals

end Shufflemath.HumanTime
