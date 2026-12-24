module

public import Shufflemath.HumanTime.Layout

@[expose] public section

/-!
# Legality and tally from pile sizes

Whether a script is legal and what it counts to depends only on the sizes of the piles.  So a
script `start, phase, route, phase, …, finish` is checked by running `start`, `finish` and one
route on sizes, however many phases there are (`deals_run`).
-/

namespace Shufflemath.HumanTime

open Function

variable {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι]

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

/-- `Action.tally`, from sizes. -/
def tallyOf : Action ι → (ι → ℕ) → ℕ × ℕ × ℕ × ℕ
  | riffle _, _ => (1, 0, 0, 0)
  | cut i j _, s => (0, 1, 0, if Apart i j s then 1 else 0)
  | stack i j, s => (0, 0, 1, if Apart i j s then 1 else 0)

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

def tallyOf : Script ι → (ι → ℕ) → ℕ × ℕ × ℕ × ℕ
  | [], _ => 0
  | a :: as, s => a.tallyOf s + tallyOf as (a.after s)

/-- `as` is legal on sizes `s`, leaves sizes `s'` and has the tally `t`. -/
structure Runs (cap : ℕ) (as : Script ι) (s s' : ι → ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Prop where
  ok : as.Ok cap s
  after : as.after s = s'
  tally : as.tallyOf s = t

variable {cap : ℕ} {as bs : Script ι} {s s' s'' : ι → ℕ} {t t' : ℕ × ℕ × ℕ × ℕ}

lemma Runs.append (h : Runs cap as s s' t) (h' : Runs cap bs s' s'' t') :
    Runs cap (as ++ bs) s s'' (t + t') := by
  induction as generalizing s t with
  | nil =>
    obtain ⟨-, rfl, rfl⟩ := h
    exact ⟨h'.ok, h'.after, by rw [← h'.tally]; exact (zero_add _).symm⟩
  | cons a as ih =>
    obtain ⟨⟨o, o'⟩, e, c⟩ := h
    have := ih ⟨o', e, rfl⟩
    refine ⟨⟨o, this.ok⟩, this.after, ?_⟩
    rw [← c]
    change _ + Script.tallyOf (as ++ bs) _ = _ + Script.tallyOf as _ + _
    rw [this.tally, add_assoc]

lemma Runs.passes {i : ι} (h2 : 2 ≤ s i) (hcap : s i ≤ cap) (r : ℕ) :
    Runs cap (List.replicate r (.riffle i)) s s (r, 0, 0, 0) := by
  induction r with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | succ r ih =>
    refine ⟨⟨⟨h2, hcap⟩, ih.ok⟩, ih.after, ?_⟩
    change (1, 0, 0, 0) + Script.tallyOf _ s = _
    rw [ih.tally]; ext <;> simp [add_comm]

/-- Sizes of the piles in a view. -/
def lens (D : ι → List (Option ℕ)) : ι → ℕ := fun x => (D x).length

lemma lens_view (a : Action ι) (D : ι → List (Option ℕ)) : lens (a.view D) = a.after (lens D) := by
  funext x
  cases a <;> simp only [lens, Action.view, Action.after, doCut, doStack, update_apply] <;>
    split_ifs <;> simp_all

lemma Runs.time (h : Runs cap as s s' t) {D : ι → List (Option ℕ)} (hD : lens D = s) :
    as.Legal cap D ∧ lens (as.view D) = s' ∧ as.total Action.tally D = t := by
  induction as generalizing D s t with
  | nil => exact ⟨trivial, hD.trans h.after, h.tally⟩
  | cons a as ih =>
    subst hD
    obtain ⟨⟨o, o'⟩, e, c⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih ⟨o', e, rfl⟩ (lens_view a D)
    refine ⟨⟨?_, h1⟩, h2, ?_⟩
    · cases a <;> simpa [Action.Ok, Action.Legal, lens, List.length_eq_zero_iff] using o
    · rw [← c]
      change _ + total _ as _ = _ + Script.tallyOf as _
      rw [h3]
      cases a <;> rfl

end Script

/-! ### Sizes packed into one number

For many slots a kernel is slow on `Runs`, which looks through all updates so far.  Here the sizes
are the digits of one number: a cut or stack takes one addition and one subtraction, and the
slots between two others are one block of digits. -/

namespace Packed

/-- Digits `f 0, …, f (n - 1)` in base `2 ^ 12`. -/
def pack (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ x ∈ Finset.range n, f x * 2 ^ (12 * x)

lemma pack_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 12) : pack n f < 2 ^ (12 * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Finset.sum_range_succ, ← pack, mul_add, mul_one, pow_add]
    have := Nat.mul_le_mul_right (2 ^ (12 * n)) (Nat.le_sub_one_of_lt (h n))
    rw [Nat.sub_mul, one_mul, mul_comm (2 ^ 12)] at this
    have : 2 ^ (12 * n) ≤ 2 ^ (12 * n) * 2 ^ 12 := Nat.le_mul_of_pos_right _ (by positivity)
    omega

lemma pack_add (i m : ℕ) (f : ℕ → ℕ) :
    pack (i + m) f = pack i f + 2 ^ (12 * i) * pack m fun x => f (i + x) := by
  rw [pack, Finset.sum_range_add, ← pack, pack, pack, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [mul_add 12, pow_add]; ring

/-- `m` digits from place `i` on. -/
def part (S i m : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight S (Nat.mul 12 i)) (Nat.pow 2 (Nat.mul 12 m))

lemma part_eq {n i m : ℕ} {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 12) (im : i + m ≤ n) :
    part (pack n f) i m = pack m fun x => f (i + x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le im
  change (pack (i + m + k) f >>> (12 * i)) % 2 ^ (12 * m) = _
  rw [Nat.shiftRight_eq_div_pow, add_assoc, pack_add, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (pack_lt h), zero_add, pack_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (pack_lt fun x => h _)]

lemma part_one {n i : ℕ} {f : ℕ → ℕ} (h : ∀ x, f x < 2 ^ 12) (hi : i < n) :
    part (pack n f) i 1 = f i := by
  rw [part_eq h hi]; simp [pack]

lemma pack_zero {m : ℕ} {f : ℕ → ℕ} : pack m f = 0 ↔ ∀ x < m, f x = 0 := by
  simp [pack, Finset.sum_eq_zero_iff]

lemma pack_update {n i v : ℕ} {f : ℕ → ℕ} (hi : i < n) :
    pack n (update f i v) + f i * 2 ^ (12 * i) = pack n f + v * 2 ^ (12 * i) := by
  have m := Finset.mem_range.mpr hi
  rw [pack, pack, ← Finset.add_sum_erase _ _ m, ← Finset.add_sum_erase _ (fun x => f x * _) m,
    update_self, Finset.sum_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]]
  ring

/-- `k n`, with `n` evaluated first. -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (m + 1)) n

@[simp] lemma force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- Is a pile strictly between places `i < j`? -/
def between (S i j : ℕ) : ℕ :=
  cond (Nat.beq (part S (Nat.succ i) (Nat.sub j (Nat.succ i))) 0) 0 1

/-- `t` cards from place `i` to place `j`. -/
def shift (S i j t : ℕ) : ℕ :=
  Nat.sub (Nat.add S (Nat.mul t (Nat.pow 2 (Nat.mul 12 j)))) (Nat.mul t (Nat.pow 2 (Nat.mul 12 i)))

/-- Run cuts and stacks on `n` packed sizes: are they legal, do they end in `E`, and do they count to
`C` cuts, `R` stacks and `M` carries, given `c`, `r`, `m` so far? -/
def runs (n E C R M : ℕ) (as : List (Action ℕ)) : ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun S c r m => Nat.beq S E && (Nat.beq c C && (Nat.beq r R && Nat.beq m M)))
    (fun a _ next S c r m => match a with
      | .riffle _ => false
      | .cut i j k => force i fun i => force j fun j => force k fun k =>
          force (part S i 1) fun x =>
          (Nat.blt i j && (Nat.blt j n && (Nat.beq (part S j 1) 0 && (Nat.blt 0 k && Nat.blt k x)))) &&
          force (shift S i j (Nat.sub x k)) fun S' => force (Nat.add m (between S i j)) fun m =>
          force (Nat.succ c) fun c => next S' c r m
      | .stack i j => force i fun i => force j fun j => force (part S j 1) fun y =>
          (Nat.blt i n && (Nat.blt j n && (Nat.blt 0 (part S i 1) && (Nat.blt 0 y &&
            cond (Nat.beq i j) false true)))) &&
          force (shift S j i y) fun S' =>
          force (Nat.add m (cond (Nat.ble i j) (between S i j) (between S j i))) fun m =>
          force (Nat.succ r) fun r => next S' c r m) as

/-- Sizes on `Fin (q + 1)`, on all numbers. -/
def ext {q : ℕ} (s : Fin (q + 1) → ℕ) (x : ℕ) : ℕ := if h : x < q + 1 then s ⟨x, h⟩ else 0

lemma ext_val {q : ℕ} (s : Fin (q + 1) → ℕ) (i : Fin (q + 1)) : ext s i = s i :=
  dite_eq_left i.isLt

lemma ext_update {q : ℕ} (s : Fin (q + 1) → ℕ) (i : Fin (q + 1)) (v : ℕ) :
    ext (update s i v) = update (ext s) i v := by
  funext x
  by_cases h : x < q + 1
  · by_cases e : x = i
    · subst e; rw [ext_val, update_self, update_self]
    · have : (⟨x, h⟩ : Fin (q + 1)) ≠ i := fun c => e (congrArg Fin.val c)
      simp [ext, h, update_of_ne e, update_of_ne this]
  · have : x ≠ i := fun c => h (c ▸ i.isLt)
    simp [ext, h, update_of_ne this]

lemma between_eq {q i j : ℕ} {s : Fin (q + 1) → ℕ} (h : ∀ x, ext s x < 2 ^ 12) (ij : i < j)
    (hj : j < q + 1) : between (pack (q + 1) (ext s)) i j =
      if Apart (Fin.ofNat (q + 1) i) (Fin.ofNat (q + 1) j) s then 1 else 0 := by
  have iff : part (pack (q + 1) (ext s)) (i + 1) (j - (i + 1)) = 0 ↔
      ¬Apart (Fin.ofNat (q + 1) i) (Fin.ofNat (q + 1) j) s := by
    rw [part_eq h (by omega), pack_zero, Apart, not_exists]
    have vi : (Fin.ofNat (q + 1) i : ℕ) = i := Nat.mod_eq_of_lt (by omega)
    have vj : (Fin.ofNat (q + 1) j : ℕ) = j := Nat.mod_eq_of_lt hj
    constructor
    · rintro z x ⟨b, x0⟩
      simp only [Fin.lt_def, vi, vj] at b
      have := z (x - (i + 1)) (by omega)
      rw [show i + 1 + (x - (i + 1)) = x by omega, ext, dite_eq_left x.isLt] at this
      exact x0 this
    · intro z x hx
      rw [ext, dite_eq_left (by omega : i + 1 + x < q + 1)]
      by_contra x0
      exact z ⟨i + 1 + x, by omega⟩ ⟨.inl (by simp only [Fin.lt_def, vi, vj]; omega), x0⟩
  change cond (Nat.beq (part _ (i + 1) (j - (i + 1))) 0) 0 1 = _
  by_cases c : part (pack (q + 1) (ext s)) (i + 1) (j - (i + 1)) = 0
  · rw [c, ite_eq_right (iff.mp c)]; rfl
  · rw [ite_eq_left (not_not.mp fun n => c (iff.mpr n))]
    cases e : Nat.beq (part (pack (q + 1) (ext s)) (i + 1) (j - (i + 1))) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) c

lemma apart_comm {ι : Type*} [LT ι] (i j : ι) (s : ι → ℕ) : Apart i j s ↔ Apart j i s := by
  simp only [Apart, or_comm]

/-- The packed run is right. -/
theorem runs_ok {cap q E C R M : ℕ} {s' : Fin (q + 1) → ℕ} (h' : ∀ x, ext s' x < 2 ^ 12)
    (hE : pack (q + 1) (ext s') = E) (as : List (Action ℕ)) :
    ∀ (s : Fin (q + 1) → ℕ) (c r m : ℕ), (∑ x, s x < 2 ^ 12) →
      runs (q + 1) E C R M as (pack (q + 1) (ext s)) c r m = true →
      ∃ c' r' m', c + c' = C ∧ r + r' = R ∧ m + m' = M ∧
        Script.Runs cap (onSlots q as) s s' (0, c', r', m') := by
  have small : ∀ s : Fin (q + 1) → ℕ, ∑ x, s x < 2 ^ 12 → ∀ x, ext s x < 2 ^ 12 := by
    intro s h x
    unfold ext; split_ifs with c
    · exact (Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans_lt h
    · norm_num
  induction as with
  | nil =>
    intro s c r m h H
    have H : (Nat.beq (pack (q + 1) (ext s)) E && (Nat.beq c C && (Nat.beq r R && Nat.beq m M))) =
      true := H
    simp only [Bool.and_eq_true, Nat.beq_eq] at H
    obtain ⟨e, rfl, rfl, rfl⟩ := H
    refine ⟨0, 0, 0, rfl, rfl, rfl, trivial, ?_, rfl⟩
    funext x
    have := part_one (small s h) x.isLt
    rw [e, ← hE, part_one h' x.isLt] at this
    rw [ext_val, ext_val] at this
    exact this.symm
  | cons a as ih =>
    intro s c r m h H
    have val : ∀ i, i < q + 1 → ext s i = s (Fin.ofNat (q + 1) i) := fun i hi => by
      rw [ext, dite_eq_left hi]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt hi).symm
    have at' : ∀ i, i < q + 1 → ((Fin.ofNat (q + 1) i : Fin (q + 1)) : ℕ) = i := fun i hi =>
      Nat.mod_eq_of_lt hi
    have ne : ∀ i j, i < q + 1 → j < q + 1 → i ≠ j → Fin.ofNat (q + 1) i ≠ Fin.ofNat (q + 1) j :=
      fun i j hi hj n e => n (by rw [← at' i hi, ← at' j hj, e])
    -- moving cards keeps the sum and the packing
    have move : ∀ (i j : Fin (q + 1)) (v w : ℕ), i ≠ j → v + w = s i + s j → s j ≤ w →
        (∑ x, update (update s j w) i v x < 2 ^ 12) ∧
          shift (pack (q + 1) (ext s)) i j (w - s j) =
            pack (q + 1) (ext (update (update s j w) i v)) := by
      intro i j v w ij e le
      have ei : ext s i = s i := ext_val s i
      have ej : ext s j = s j := ext_val s j
      have nn : (i : ℕ) ≠ j := fun c => ij (Fin.ext c)
      constructor
      · refine lt_of_eq_of_lt ?_ h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ s (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ij.symm, Finset.mem_univ j⟩),
          ← Finset.add_sum_erase _ s (Finset.mem_erase.mpr ⟨ij.symm, Finset.mem_univ j⟩),
          Finset.sum_congr rfl fun x hx => by
            rw [update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)),
              update_of_ne (Finset.ne_of_mem_erase hx)],
          update_self, update_of_ne ij.symm, update_self]
        have : ((Finset.univ.erase i).erase j).sum s = ∑ x ∈ (Finset.univ.erase i).erase j, s x := rfl
        rw [this]; omega
      · have a := pack_update (f := ext s) (v := w) j.isLt
        have b := pack_update (f := update (ext s) j w) (v := v) i.isLt
        rw [update_of_ne nn, ei] at b
        rw [ej] at a
        rw [ext_update, ext_update]
        change pack (q + 1) (ext s) + (w - s j) * 2 ^ (12 * (j : ℕ)) - (w - s j) * 2 ^ (12 * (i : ℕ)) = _
        have vw : s i = v + (w - s j) := by omega
        have ww : w = s j + (w - s j) := by omega
        generalize w - s j = t at *
        rw [vw, add_mul] at b
        rw [ww, add_mul] at a
        rw [← ww] at a
        omega
    rcases a with i | ⟨i, j, k⟩ | ⟨i, j⟩
    · exact absurd H (by simp [runs])
    · set S := pack (q + 1) (ext s)
      have H : (force i fun i => force j fun j => force k fun k => force (part S i 1) fun x =>
          (Nat.blt i j && (Nat.blt j (q + 1) && (Nat.beq (part S j 1) 0 && (Nat.blt 0 k && Nat.blt k x)))) &&
          force (shift S i j (x - k)) fun S' => force (m + between S i j) fun m =>
          force (c + 1) fun c => runs (q + 1) E C R M as S' c r m) = true := H
      simp only [force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at H
      obtain ⟨⟨ij, jq, j0, k0, kx⟩, H⟩ := H
      have iq : i < q + 1 := ij.trans jq
      rw [part_one (small s h) iq, val i iq] at kx H
      rw [part_one (small s h) jq, val j jq] at j0
      have n := ne i j iq jq ij.ne
      obtain ⟨h1, h2⟩ := move (Fin.ofNat _ i) (Fin.ofNat _ j) k (s (Fin.ofNat _ i) - k) n
        (by omega) (by omega)
      rw [at' i iq, at' j jq, j0, Nat.sub_zero] at h2
      rw [h2] at H
      obtain ⟨c', r', m', e1, e2, e3, R'⟩ := ih _ _ _ _ h1 H
      have aft : (Action.cut (Fin.ofNat (q + 1) i) (Fin.ofNat (q + 1) j) k).after s =
          update (update s (Fin.ofNat _ j) (s (Fin.ofNat _ i) - k)) (Fin.ofNat _ i) k := by
        rw [Action.after, min_eq_left kx.le]
      refine ⟨c' + 1, r', between S i j + m', by omega, e2, by omega, ⟨⟨n, j0, k0, kx⟩, ?_⟩, ?_, ?_⟩
      · rw [aft]; exact R'.ok
      · change Script.after _ (Action.after _ s) = s'
        rw [aft]; exact R'.after
      · change Action.tallyOf _ s + Script.tallyOf _ (Action.after _ s) = _
        rw [aft]
        refine (congrArg _ R'.tally).trans ?_
        rw [Action.tallyOf, ← between_eq (small s h) ij jq]
        ext <;> simp [add_comm]; rfl
    · set S := pack (q + 1) (ext s)
      have H : (force i fun i => force j fun j => force (part S j 1) fun y =>
          (Nat.blt i (q + 1) && (Nat.blt j (q + 1) && (Nat.blt 0 (part S i 1) && (Nat.blt 0 y &&
            cond (Nat.beq i j) false true)))) &&
          force (shift S j i y) fun S' =>
          force (m + cond (Nat.ble i j) (between S i j) (between S j i)) fun m =>
          force (r + 1) fun r => runs (q + 1) E C R M as S' c r m) = true := H
      simp only [force_eq, Bool.and_eq_true, Nat.blt_eq] at H
      obtain ⟨⟨iq, jq, i0, j0, nij⟩, H⟩ := H
      have nij : i ≠ j := fun e => by subst e; simp at nij
      rw [part_one (small s h) iq, val i iq] at i0
      rw [part_one (small s h) jq, val j jq] at j0 H
      have n := ne i j iq jq nij
      obtain ⟨h1, h2⟩ := move (Fin.ofNat _ j) (Fin.ofNat _ i) 0 (s (Fin.ofNat _ i) + s (Fin.ofNat _ j))
        n.symm (by omega) (by omega)
      rw [at' i iq, at' j jq, Nat.add_sub_cancel_left] at h2
      rw [h2] at H
      obtain ⟨c', r', m', e1, e2, e3, R'⟩ := ih _ _ _ _ h1 H
      set b := cond (Nat.ble i j) (between S i j) (between S j i)
      have hb : b = if Apart (Fin.ofNat (q + 1) i) (Fin.ofNat (q + 1) j) s then 1 else 0 := by
        rcases lt_or_gt_of_ne nij with l | l
        · rw [show b = _ from congrArg (cond · _ _) (Nat.ble_eq_true_of_le l.le)]
          exact between_eq (small s h) l jq
        · have : Nat.ble i j = false := by
            cases e : Nat.ble i j
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
          rw [show b = _ from congrArg (cond · _ _) this]
          simp only [Bool.cond_false, apart_comm (Fin.ofNat (q + 1) i)]
          exact between_eq (small s h) l iq
      refine ⟨c', r' + 1, b + m', e1, by omega, by omega, ⟨⟨n, i0.ne', j0.ne'⟩, R'.ok⟩, R'.after, ?_⟩
      change Action.tallyOf _ s + Script.tallyOf _ (Action.after _ s) = _
      refine (congrArg _ R'.tally).trans ?_
      rw [Action.tallyOf, ← hb]
      ext <;> simp [add_comm]

theorem _root_.Shufflemath.HumanTime.Script.Runs.packed {cap q C R M : ℕ} {as : List (Action ℕ)} {s s' : Fin (q + 1) → ℕ}
    (h : ∑ x, s x < 2 ^ 12) (h' : ∀ x, s' x < 2 ^ 12)
    (H : force (pack (q + 1) (ext s')) (fun E => force (pack (q + 1) (ext s)) fun S =>
      runs (q + 1) E C R M as S 0 0 0) = true) : Script.Runs cap (onSlots q as) s s' (0, C, R, M) := by
  rw [force_eq, force_eq] at H
  obtain ⟨c, r, m, rfl, rfl, rfl, ok⟩ := runs_ok (cap := cap) (s' := s') (fun x => by
    unfold ext; split_ifs
    · exact h' _
    · norm_num) rfl as s 0 0 0 h H
  simpa only [zero_add] using ok

end Packed

/-- One pile of `N` cards in slot `a`. -/
def onlySize (a : ι) (N : ℕ) : ι → ℕ := update (fun _ => 0) a N

theorem Script.Runs.plays {cap N : ℕ} {as : Script ι} {a b : ι} {t : ℕ × ℕ × ℕ × ℕ} {s' : ι → ℕ}
    (h : Script.Runs cap as (onlySize a N) s' t) (hs' : ∀ i ≠ b, s' i = 0) :
    as.Plays cap N a b ∧ as.total Action.tally (newView N a) = t := by
  obtain ⟨h1, h2, h3⟩ := h.time (D := newView N a) (by
    funext x; simp only [Script.lens, onlySize, onePile, update_apply]; split_ifs <;> simp)
  exact ⟨⟨h1, fun i hi => List.length_eq_zero_iff.mp ((congrFun h2 i).trans (hs' i hi))⟩, h3⟩

section Deals

variable {p cap m : ℕ} {slot : Fin p → ι} {s s' : ι → ℕ} {route finish : Script ι}
  {t t' : ℕ × ℕ × ℕ × ℕ}

lemma sweep_runs (h : ∀ u, s (slot u) = m) (m2 : 2 ≤ m) (hm : m ≤ cap) (r : Fin p → ℕ)
    (us : List (Fin p)) :
    Script.Runs cap (sweepScript slot r us) s s ((us.map r).sum, 0, 0, 0) := by
  induction us with
  | nil =>
    change Script.Runs cap [] s s _
    exact ⟨trivial, rfl, rfl⟩
  | cons u us ih =>
    have := (Script.Runs.passes (i := slot u) (by rw [h u]; exact m2)
      (by rw [h u]; exact hm) (r u)).append ih
    rw [sweepScript, List.flatMap_cons, List.map_cons, List.sum_cons]
    exact this

theorem deals_run (h : ∀ u, s (slot u) = m) (m2 : 2 ≤ m) (hm : m ≤ cap)
    (hr : Script.Runs cap route s s t) (hf : Script.Runs cap finish s s' t')
    (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) :
    Script.Runs cap (deals slot route finish r rs) s s'
      ((((r :: rs).map fun r => ∑ u, r u).sum, 0, 0, 0) + rs.length • t + t') := by
  have sum : ∀ r : Fin p → ℕ, ((List.finRange p).map r).sum = ∑ u, r u := fun r =>
    (Fin.sum_univ_def r).symm
  induction rs generalizing r with
  | nil =>
    have := (sweep_runs h m2 hm r (List.finRange p)).append hf
    rw [sum] at this
    simpa [deals] using this
  | cons r' rs ih =>
    have := (sweep_runs h m2 hm r (List.finRange p)).append (hr.append (ih r'))
    rw [sum] at this
    refine ⟨this.ok, this.after, this.tally.trans ?_⟩
    simp only [List.map_cons, List.sum_cons, List.length_cons, succ_nsmul]
    ext <;> simp <;> ring

end Deals

end Shufflemath.HumanTime
