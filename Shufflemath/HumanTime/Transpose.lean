module

public import Shufflemath.HumanTime.AnyHands
public import Shufflemath.HumanTime.Sizes
public import Shufflemath.HumanTime.Layout

@[expose] public section

/-!
# A legal route for any number of piles

Every pile `u` is one card, then a block of `W u v` cards for every other pile `v`, then a tail of what stays.  The route exchanges block
`j` of pile `i` with block `i` of pile `j`, for all `i < j`, where `W i j = W j i`: it transposes the matrix of blocks (`transpose_moves`).  Heads and tails stay, so there is
always something above and below a block and all cuts are legal.  One exchange takes four cuts and four stacks.
-/

namespace Shufflemath.HumanTime

open Function FiniteDeck

variable {ι : Type*} [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] {α : Type*} {cap : ℕ}

/-! ### Cuts and stacks on lists -/

/-- Sizes of the piles. -/
def len (S : ι → List α) : ι → ℕ := fun x => (S x).length

/-- `as` consists of `c` cuts and `d` stacks, is legal on `S` and leaves `S'`. -/
structure Moves (cap : ℕ) (as : Script ι) (S S' : ι → List α) (c d : ℕ) : Prop where
  still : as.Still
  move : as.move S = S'
  run : ∃ m ≤ c + d, Script.Runs cap Action.tallyOf as (len S) (len S') (0, c, d, m)

variable {as bs : Script ι} {S S' S'' : ι → List α} {c d c' d' : ℕ}

lemma Moves.nil (S : ι → List α) : Moves cap [] S S 0 0 := ⟨trivial, rfl, 0, le_rfl, trivial, rfl, rfl⟩

lemma Moves.append (h : Moves cap as S S' c d) (h' : Moves cap bs S' S'' c' d') :
    Moves cap (as ++ bs) S S'' (c + c') (d + d') := by
  obtain ⟨m, hm, run⟩ := h.run
  obtain ⟨m', hm', run'⟩ := h'.run
  refine ⟨?_, ?_, m + m', by omega, by simpa using run.append run'⟩
  · have := h.still
    clear run h
    induction as with
    | nil => exact h'.still
    | cons a as ih => cases a <;> first | exact this.elim | exact ih this
  · rw [← h'.move, ← h.move]
    clear run h
    induction as generalizing S with
    | nil => rfl
    | cons a as ih => cases a <;> exact ih

lemma Moves.cut {i j : ι} {k : ℕ} (ij : i ≠ j) (hj : S j = []) (k0 : 0 < k) (hk : k < (S i).length) :
    Moves cap [.cut i j k] S (doCut i j k S) 1 0 := by
  refine ⟨trivial, rfl, if Apart i j (len S) then 1 else 0, by split_ifs <;> omega, ⟨⟨ij, ?_, k0, hk⟩, trivial⟩, ?_, ?_⟩
  · simp [len, hj]
  · funext x
    simp only [Script.after, Action.after, len, doCut, update_apply]
    split_ifs <;> simp_all
  · simp [Script.sumOf, Action.weigh]

lemma Moves.stack {i j : ι} (ij : i ≠ j) (hi : S i ≠ []) (hj : S j ≠ []) :
    Moves cap [.stack i j] S (doStack i j S) 0 1 := by
  refine ⟨trivial, rfl, if Apart i j (len S) then 1 else 0, by split_ifs <;> omega, ⟨⟨ij, ?_, ?_⟩, trivial⟩, ?_, ?_⟩
  · simpa [len] using hi
  · simpa [len] using hj
  · funext x
    simp only [Script.after, Action.after, len, doStack, update_apply]
    split_ifs <;> simp_all
  · simp [Script.sumOf, Action.weigh]

/-- Exchange the middles of two piles, with four empty places. -/
lemma exchange_moves {i j x y z w : ι} (ne : [i, j, x, y, z, w].Nodup) (hx : S x = []) (hy : S y = []) (hz : S z = [])
    (hw : S w = []) {A B C A' B' C' : List α} (hi : S i = A ++ B ++ C) (hj : S j = A' ++ B' ++ C') (a : A ≠ [])
    (b : B ≠ []) (c : C ≠ []) (a' : A' ≠ []) (b' : B' ≠ []) (c' : C' ≠ []) :
    Moves cap [.cut i x A.length, .cut x y B.length, .cut j z A'.length, .cut z w B'.length,
      .stack i z, .stack i y, .stack j x, .stack j w] S (update (update S i (A ++ B' ++ C)) j (A' ++ B ++ C')) 4 4 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ne
  obtain ⟨⟨ij, ix, iy, iz, iw⟩, ⟨jx, jy, jz, jw⟩, ⟨xy, xz, xw⟩, ⟨yz, yw⟩, zw, -⟩ := ne
  have pos : ∀ {l : List α}, l ≠ [] → 0 < l.length := fun h => List.length_pos_iff.mpr h
  have := pos a; have := pos b; have := pos c; have := pos a'; have := pos b'; have := pos c'
  let S1 := update (update S x (B ++ C)) i A
  let S2 := update (update S1 y C) x B
  let S3 := update (update S2 z (B' ++ C')) j A'
  let S4 := update (update S3 w C') z B'
  let S5 := update (update S4 i (A ++ B')) z []
  let S6 := update (update S5 i (A ++ B' ++ C)) y []
  let S7 := update (update S6 j (A' ++ B)) x []
  have h1 : Moves cap [.cut i x A.length] S S1 1 0 := by
    have := Moves.cut (cap := cap) (S := S) (k := A.length) ix hx (by omega) (by rw [hi]; simp; omega)
    rwa [doCut, hi, List.append_assoc, List.drop_left, List.take_left] at this
  have h2 : Moves cap [.cut x y B.length] S1 S2 1 0 := by
    have e : S1 x = B ++ C := by simp [S1, Ne.symm ix]
    have := Moves.cut (cap := cap) (S := S1) (k := B.length) xy (by simp [S1, Ne.symm iy, Ne.symm xy, hy]) (by omega)
      (by rw [e]; simp; omega)
    rwa [doCut, e, List.drop_left, List.take_left] at this
  have h3 : Moves cap [.cut j z A'.length] S2 S3 1 0 := by
    have e : S2 j = A' ++ (B' ++ C') := by simp [S2, S1, Ne.symm ij, jx, jy, hj]
    have := Moves.cut (cap := cap) (S := S2) (k := A'.length) jz
      (by simp [S2, S1, Ne.symm iz, Ne.symm xz, Ne.symm yz, hz]) (by omega) (by rw [e]; simp; omega)
    rwa [doCut, e, List.drop_left, List.take_left] at this
  have h4 : Moves cap [.cut z w B'.length] S3 S4 1 0 := by
    have e : S3 z = B' ++ C' := by simp [S3, Ne.symm jz]
    have := Moves.cut (cap := cap) (S := S3) (k := B'.length) zw
      (by simp [S3, S2, S1, Ne.symm iw, Ne.symm jw, Ne.symm xw, Ne.symm yw, Ne.symm zw, hw]) (by omega) (by rw [e]; simp; omega)
    rwa [doCut, e, List.drop_left, List.take_left] at this
  have h5 : Moves cap [.stack i z] S4 S5 0 1 := by
    have e : S4 i = A := by simp [S4, S3, S2, S1, ij, ix, iy, iz, iw]
    have e' : S4 z = B' := by simp [S4]
    have := Moves.stack (cap := cap) (S := S4) iz (by rwa [e]) (by rwa [e'])
    rwa [doStack, e, e'] at this
  have h6 : Moves cap [.stack i y] S5 S6 0 1 := by
    have e : S5 i = A ++ B' := by simp [S5, iz]
    have e' : S5 y = C := by simp [S5, S4, S3, S2, S1, yz, Ne.symm iy, yw, Ne.symm jy, Ne.symm xy]
    have := Moves.stack (cap := cap) (S := S5) iy (by rw [e]; simp [a]) (by rwa [e'])
    rwa [doStack, e, e'] at this
  have h7 : Moves cap [.stack j x] S6 S7 0 1 := by
    have e : S6 j = A' := by simp [S6, S5, S4, S3, jy, Ne.symm ij, jz, jw]
    have e' : S6 x = B := by simp [S6, S5, S4, S3, S2, xy, Ne.symm ix, xz, xw, Ne.symm jx]
    have := Moves.stack (cap := cap) (S := S6) jx (by rwa [e]) (by rwa [e'])
    rwa [doStack, e, e'] at this
  have h8 : Moves cap [.stack j w] S7 (update (update S i (A ++ B' ++ C)) j (A' ++ B ++ C')) 0 1 := by
    have e : S7 j = A' ++ B := by simp [S7, jx]
    have e' : S7 w = C' := by
      simp [S7, S6, S5, S4, Ne.symm xw, Ne.symm jw, Ne.symm yw, Ne.symm iw, Ne.symm zw]
    have := Moves.stack (cap := cap) (S := S7) jw (by rw [e]; simp [a']) (by rwa [e'])
    rw [doStack, e, e'] at this
    convert this using 1
    funext t
    simp only [S7, S6, S5, S4, S3, S2, S1, update_apply]
    by_cases tw : t = w
    · subst tw; simp [Ne.symm iw, Ne.symm jw, hw]
    by_cases tj : t = j
    · subst tj; simp [jw]
    by_cases tx : t = x
    · subst tx; simp [xw, Ne.symm ix, Ne.symm jx, hx]
    by_cases ty : t = y
    · subst ty; simp [yw, Ne.symm iy, Ne.symm jy, Ne.symm xy, hy]
    by_cases ti : t = i
    · subst ti; simp [iw, ij, ix, iy]
    by_cases tz : t = z
    · subst tz; simp [zw, Ne.symm jz, Ne.symm xz, Ne.symm yz, Ne.symm iz, hz]
    simp [tw, tj, tx, ty, ti, tz]
  exact (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append h8)))))))

/-! ### Piles of blocks -/

section Piles

variable {p : ℕ} {who : ι → Option (Fin p)} {slot : Fin p → ι}

omit [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] in
/-- Pile `u` holds `F u`. -/
def inSlots (who : ι → Option (Fin p)) (F : Fin p → List α) (x : ι) : List α := (who x).elim [] F

omit [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] in
lemma inSlots_slot (hold : Holds who slot) (F : Fin p → List α) (u : Fin p) : inSlots who F (slot u) = F u := by
  rw [inSlots, (hold _ _).mpr rfl]; rfl

omit [LT ι] [DecidableLT ι] [Fintype ι] in
lemma inSlots_update (hold : Holds who slot) (F : Fin p → List α) (u : Fin p) (l : List α) :
    update (inSlots who F) (slot u) l = inSlots who (update F u l) := by
  funext x
  by_cases h : x = slot u
  · subst h; rw [update_self, inSlots_slot hold, update_self]
  · rw [update_of_ne h]
    unfold inSlots
    cases e : who x with
    | none => rfl
    | some v =>
      have : v ≠ u := fun c => h (c ▸ (hold _ _).mp e)
      simp [update_of_ne this]

/-- Cards in block `v` of pile `u`: none for the pile itself. -/
def across (W : ℕ → ℕ → ℕ) (u v : ℕ) : ℕ := if u = v then 0 else W u v

/-- Where block `v` of pile `u` starts. -/
def above (W : ℕ → ℕ → ℕ) (u v : ℕ) : ℕ := 1 + ∑ k ∈ Finset.range v, across W u k

lemma above_zero (W : ℕ → ℕ → ℕ) (u : ℕ) : above W u 0 = 1 := by simp [above]

lemma above_succ (W : ℕ → ℕ → ℕ) (u v : ℕ) : above W u (v + 1) = above W u v + across W u v := by
  rw [above, Finset.sum_range_succ, ← add_assoc]; rfl

lemma above_mono (W : ℕ → ℕ → ℕ) (u : ℕ) : Monotone (above W u) :=
  monotone_nat_of_le_succ fun v => by rw [above_succ]; exact Nat.le_add_right _ _

lemma across_comm {W : ℕ → ℕ → ℕ} (sym : ∀ u v, W u v = W v u) (u v : ℕ) : across W u v = across W v u := by
  simp only [across, eq_comm, sym u v]

/-- Head, blocks, tail. -/
def blocks (h t : Fin p → List α) (M : Fin p → Fin p → List α) (u : Fin p) : List α :=
  h u ++ (List.finRange p).flatMap (M u) ++ t u

/-- Exchange block `j` of pile `i` with block `i` of pile `j`. -/
def exch (i j : Fin p) (M : Fin p → Fin p → List α) (a b : Fin p) : List α :=
  if a = i ∧ b = j then M j i else if a = j ∧ b = i then M i j else M a b

def exchScript (slot : Fin p → ι) (x y z w : ι) (W : ℕ → ℕ → ℕ) (i j : Fin p) : Script ι :=
  [.cut (slot i) x (above W i j), .cut x y (W i j), .cut (slot j) z (above W j i), .cut z w (W j i),
    .stack (slot i) z, .stack (slot i) y, .stack (slot j) x, .stack (slot j) w]

lemma split_blocks (f : Fin p → List α) (j : Fin p) : (List.finRange p).flatMap f =
    ((List.finRange p).take j).flatMap f ++ f j ++ ((List.finRange p).drop (j + 1)).flatMap f := by
  have hj : (j : ℕ) < (List.finRange p).length := by simp
  conv_lhs => rw [← List.take_append_drop j (List.finRange p), List.drop_eq_getElem_cons hj]
  simp

lemma len_blocks {W : ℕ → ℕ → ℕ} {f : Fin p → List α} {u : ℕ} (hf : ∀ v : Fin p, (f v).length = across W u v) :
    ∀ v ≤ p, 1 + (((List.finRange p).take v).flatMap f).length = above W u v := fun v => by
  induction v with
  | zero => intro _; simp [above_zero]
  | succ v ih =>
    intro hv
    have h : v < (List.finRange p).length := by simpa using hv
    rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.length_append, ← add_assoc, ih (by omega), above_succ]
    simp [hf]

theorem exch_moves (hold : Holds who slot) {x y z w : ι} (out : ∀ e ∈ [x, y, z, w], who e = none) (ne : [x, y, z, w].Nodup)
    {W : ℕ → ℕ → ℕ} (pos : ∀ u v, 0 < W u v) {h t : Fin p → List α} (hh : ∀ u, (h u).length = 1) (ht : ∀ u, t u ≠ [])
    {M : Fin p → Fin p → List α} (hM : ∀ u v : Fin p, (M u v).length = across W u v) {i j : Fin p} (ij : i ≠ j) :
    Moves cap (exchScript slot x y z w W i j) (inSlots who (blocks h t M)) (inSlots who (blocks h t (exch i j M))) 4 4 := by
  have none : ∀ e ∈ [x, y, z, w], inSlots who (blocks h t M) e = [] := fun e he => by rw [inSlots, out e he]; rfl
  have far : ∀ u, ∀ e ∈ [x, y, z, w], slot u ≠ e := fun u e he c => by
    have := (hold e u).mpr c.symm
    rw [out e he] at this; cases this
  have sl : slot i ≠ slot j := fun c => ij (by
    have a := (hold (slot i) i).mpr rfl
    rw [(hold (slot i) j).mpr c] at a; exact (Option.some.inj a).symm)
  let A := fun u v : Fin p => h u ++ ((List.finRange p).take v).flatMap (M u)
  let C := fun u v : Fin p => ((List.finRange p).drop (v + 1)).flatMap (M u) ++ t u
  have cut : ∀ u v, blocks h t M u = A u v ++ M u v ++ C u v := fun u v => by
    rw [blocks, split_blocks (M u) v]; simp [A, C]
  have lA : ∀ u v : Fin p, (A u v).length = above W u v := fun u v => by
    simp only [A]; rw [List.length_append, hh, len_blocks (hM u) v v.isLt.le]
  have side : ∀ {u v : Fin p}, u ≠ v → (M u v).length = W u v := fun {u v} uv => by
    rw [hM, across, ite_eq_right fun c => uv (Fin.ext c)]
  have full : ∀ {u v : Fin p}, u ≠ v → M u v ≠ [] := fun {u v} uv c => by have s := side uv; rw [c] at s; exact absurd s (pos u v).ne
  have a0 : ∀ u v : Fin p, A u v ≠ [] := fun u v c => by
    have := congrArg List.length c; simp only [A, List.length_append, hh] at this; simp at this
  have c0 : ∀ u v, C u v ≠ [] := fun u v => by simp [C, ht]
  have go := exchange_moves (cap := cap) (S := inSlots who (blocks h t M)) (i := slot i) (j := slot j) (x := x) (y := y) (z := z) (w := w)
    (by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fun c => far j _ c rfl, ne⟩⟩
      intro c
      rcases List.mem_cons.mp c with c | c
      · exact sl c
      · exact far i _ c rfl)
    (none x (by simp)) (none y (by simp)) (none z (by simp)) (none w (by simp))
    ((inSlots_slot hold _ i).trans (cut i j)) ((inSlots_slot hold _ j).trans (cut j i))
    (a0 i j) (full ij) (c0 i j) (a0 j i) (full ij.symm) (c0 j i)
  rw [lA, lA, side ij, side ij.symm, inSlots_update hold, inSlots_update hold] at go
  have same : update (update (blocks h t M) i (A i j ++ M j i ++ C i j)) j (A j i ++ M i j ++ C j i) = blocks h t (exch i j M) := by
    -- away from block `b` nothing changes
    have rest : ∀ (a b : Fin p) (f : Fin p → List α), (∀ v ≠ b, f v = M a v) → A a b ++ f b ++ C a b = h a ++ (List.finRange p).flatMap f ++ t a := by
      intro a b f hf
      have nd := List.nodup_finRange p
      have hb : (b : ℕ) < (List.finRange p).length := by simp
      rw [← List.take_append_drop b (List.finRange p), List.drop_eq_getElem_cons hb, List.getElem_finRange] at nd
      have e : Fin.cast (List.length_finRange (n := p)) ⟨b, hb⟩ = b := rfl
      rw [split_blocks f b]
      have l1 : ((List.finRange p).take b).flatMap f = ((List.finRange p).take b).flatMap (M a) :=
        List.flatMap_congr fun v hv => hf v fun c => (List.nodup_append.mp nd).2.2 v hv b (by simp) c
      have l2 : ((List.finRange p).drop (b + 1)).flatMap f = ((List.finRange p).drop (b + 1)).flatMap (M a) :=
        List.flatMap_congr fun v hv => hf v fun c =>
          (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by subst c; simpa using hv)
      rw [l1, l2]; simp [A, C]
    funext u
    by_cases uj : u = j
    · subst uj
      rw [update_self, blocks, ← rest u i (exch i u M u) fun v hv => by simp [exch, hv, Ne.symm ij]]
      simp [exch, Ne.symm ij]
    rw [update_of_ne uj]
    by_cases ui : u = i
    · subst ui
      rw [update_self, blocks, ← rest u j (exch u j M u) fun v hv => by simp [exch, hv, ij]]
      simp [exch]
    rw [update_of_ne ui]
    have : exch i j M u = M u := by funext v; simp [exch, ui, uj]
    simp [blocks, this]
  rw [same] at go
  exact go

/-- The route: all pairs in `L`. -/
def pairsScript (slot : Fin p → ι) (x y z w : ι) (W : ℕ → ℕ → ℕ) (L : List (Fin p × Fin p)) : Script ι :=
  L.flatMap fun ij => exchScript slot x y z w W ij.1 ij.2

theorem transpose_moves (hold : Holds who slot) {x y z w : ι} (out : ∀ e ∈ [x, y, z, w], who e = none)
    (ne : [x, y, z, w].Nodup) {W : ℕ → ℕ → ℕ} (wsym : ∀ u v, W u v = W v u) (pos : ∀ u v, 0 < W u v) {h t : Fin p → List α} (hh : ∀ u, (h u).length = 1)
    (ht : ∀ u, t u ≠ []) (L : List (Fin p × Fin p)) (lt : ∀ ij ∈ L, ij.1 < ij.2) (nd : L.Nodup)
    {M : Fin p → Fin p → List α} (hM : ∀ u v : Fin p, (M u v).length = across W u v) :
    Moves cap (pairsScript slot x y z w W L) (inSlots who (blocks h t M))
      (inSlots who (blocks h t fun a b => if (a, b) ∈ L ∨ (b, a) ∈ L then M b a else M a b)) (4 * L.length) (4 * L.length) := by
  induction L generalizing M with
  | nil => simpa [pairsScript] using Moves.nil (cap := cap) (inSlots who (blocks h t M))
  | cons ij L ih =>
    obtain ⟨i, j⟩ := ij
    have ij : i < j := lt (i, j) (by simp)
    obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
    have rev : (j, i) ∉ L := fun c => absurd (lt _ (List.mem_cons_of_mem _ c)) (not_lt.mpr ij.le)
    have one := exch_moves (cap := cap) hold out ne pos hh ht hM ij.ne
    have := one.append (ih (fun x hx => lt x (List.mem_cons_of_mem _ hx)) nd (M := exch i j M)
      fun u v => by
        have sym : ∀ a b : Fin p, across W a b = across W b a := fun a b => across_comm wsym a b
        unfold exch
        split_ifs with a b
        · rw [hM, a.1, a.2, sym]
        · rw [hM, b.1, b.2, sym]
        · exact hM _ _)
    have same : (fun a b => if (a, b) ∈ (i, j) :: L ∨ (b, a) ∈ (i, j) :: L then M b a else M a b) =
        fun a b => if (a, b) ∈ L ∨ (b, a) ∈ L then exch i j M b a else exch i j M a b := by
      funext a b
      by_cases c1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := c1
        simp [new, rev, exch]
      by_cases c2 : a = j ∧ b = i
      · obtain ⟨rfl, rfl⟩ := c2
        simp [new, rev, exch, ij.ne, ij.ne']
      have c3 : ¬(b = i ∧ a = j) := fun c => c2 ⟨c.2, c.1⟩
      have c4 : ¬(b = j ∧ a = i) := fun c => c1 ⟨c.2, c.1⟩
      simp [exch, c1, c2, c3, c4]
    rw [same, List.length_cons, mul_add, mul_one, add_comm]
    exact this

/-! ### Dealing out and gathering -/

/-- `P k` cards in the first `k` piles of `m 0, m 1, …`. -/
def before (m : ℕ → ℕ) (k : ℕ) : ℕ := ∑ v ∈ Finset.range k, m v

/-- Piles `0, …, k` lie together in slot 0. -/
def gathered (who : ι → Option (Fin p)) (m : ℕ → ℕ) (k : ℕ) : ι → List ℕ := inSlots who fun u =>
  if (u : ℕ) = 0 then List.range (before m (k + 1)) else if k < u then (List.range (m u)).map (before m u + ·) else []

def gather (s : ℕ → ι) : ℕ → Script ι
  | 0 => []
  | k + 1 => gather s k ++ [.stack (s 0) (s (k + 1))]

def dealOut (s : ℕ → ι) (m : ℕ → ℕ) : ℕ → Script ι
  | 0 => []
  | k + 1 => .cut (s 0) (s (k + 1)) (before m (k + 1)) :: dealOut s m k

lemma gathered_step {s : ℕ → ι} (hold : Holds who fun u : Fin p => s u) {m : ℕ → ℕ} (hm : ∀ v, 0 < m v) {k : ℕ} (hk : k + 1 < p) :
    Moves cap [.stack (s 0) (s (k + 1))] (gathered who m k) (gathered who m (k + 1)) 0 1 ∧
      Moves cap [.cut (s 0) (s (k + 1)) (before m (k + 1))] (gathered who m (k + 1)) (gathered who m k) 1 0 := by
  let o : Fin p := ⟨0, by omega⟩
  let v : Fin p := ⟨k + 1, hk⟩
  have ov : s 0 ≠ s (k + 1) := fun c => by
    have a := (hold (s 0) o).mpr rfl
    rw [(hold (s 0) v).mpr c] at a
    exact absurd (congrArg Fin.val (Option.some.inj a)) (by simp [o, v])
  have at0 : ∀ k, gathered who m k (s 0) = List.range (before m (k + 1)) := fun k =>
    (inSlots_slot hold _ o).trans (by simp [o])
  have atv : ∀ l, gathered who m l (s (k + 1)) = if l < k + 1 then (List.range (m (k + 1))).map (before m (k + 1) + ·) else [] :=
    fun l => (inSlots_slot hold _ v).trans (by simp [v])
  have pos : ∀ k, 0 < before m (k + 1) := fun k => by
    rw [before, Finset.sum_range_succ]; have := hm k; omega
  have grow : before m (k + 1 + 1) = before m (k + 1) + m (k + 1) := Finset.sum_range_succ _ _
  have others : ∀ (l l' : List ℕ) (a b : ℕ), (a = k ∧ b = k + 1 ∨ a = k + 1 ∧ b = k) → gathered who m b (s 0) = l →
      gathered who m b (s (k + 1)) = l' →
      update (update (gathered who m a) (s 0) l) (s (k + 1)) l' = gathered who m b := by
    intro l l' a b ab hl hl'
    funext x
    by_cases xv : x = s (k + 1)
    · subst xv; rw [update_self, hl']
    rw [update_of_ne xv]
    by_cases x0 : x = s 0
    · subst x0; rw [update_self, hl]
    rw [update_of_ne x0]
    simp only [gathered, inSlots]
    cases e : who x with
    | none => rfl
    | some u =>
      have xu : x = s u := (hold x u).mp e
      have u0 : (u : ℕ) ≠ 0 := fun c => x0 (by rw [xu, c])
      have uk : (u : ℕ) ≠ k + 1 := fun c => xv (by rw [xu, c])
      have : a < (u : ℕ) ↔ b < (u : ℕ) := by omega
      simp [u0, this]
  constructor
  · have := Moves.stack (cap := cap) (S := gathered who m k) ov
      (by rw [at0]; exact fun c => absurd (pos k) (by simpa using congrArg List.length c))
      (by rw [atv, ite_eq_left (by omega)]; exact fun c => absurd (hm (k + 1)) (by simpa using congrArg List.length c))
    rwa [doStack, others _ _ k (k + 1) (.inl ⟨rfl, rfl⟩)] at this
    · rw [at0, at0, atv, ite_eq_left (by omega), grow, List.range_add]
    · rw [atv, ite_eq_right (by omega)]
  · have := Moves.cut (cap := cap) (S := gathered who m (k + 1)) (k := before m (k + 1)) ov
      (by rw [atv, ite_eq_right (by omega)]) (pos k) (by rw [at0, List.length_range, grow]; have := hm (k + 1); omega)
    rwa [doCut, update_comm (Ne.symm ov), others _ _ (k + 1) k (.inr ⟨rfl, rfl⟩)] at this
    · rw [at0, at0, grow, List.range_add, List.take_left' (by simp)]
    · rw [at0, atv, ite_eq_left (by omega), grow, List.range_add, List.drop_left' (by simp)]

lemma gather_moves {s : ℕ → ι} (hold : Holds who fun u : Fin p => s u) {m : ℕ → ℕ} (hm : ∀ v, 0 < m v) {k : ℕ} (hk : k < p) :
    Moves cap (gather s k) (gathered who m 0) (gathered who m k) 0 k ∧
      Moves cap (dealOut s m k) (gathered who m k) (gathered who m 0) k 0 := by
  induction k with
  | zero => exact ⟨.nil _, .nil _⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨a', b'⟩ := gathered_step (cap := cap) hold hm hk
    exact ⟨a.append a', by simpa [add_comm, dealOut] using b'.append b⟩

omit [LT ι] [DecidableLT ι] [Fintype ι] in
lemma gathered_all {s : ℕ → ι} (hold : Holds who fun u : Fin p => s u) (p0 : 0 < p) (m : ℕ → ℕ) :
    gathered who m (p - 1) = newDeck (before m p) (s 0) := by
  funext x
  by_cases x0 : x = s 0
  · subst x0
    rw [newDeck, onePile_same]
    refine (inSlots_slot hold _ ⟨0, p0⟩).trans ?_
    simp [Nat.sub_add_cancel p0]
  · rw [newDeck, onePile, update_of_ne x0]
    simp only [gathered, inSlots]
    cases e : who x with
    | none => rfl
    | some u =>
      have xu : x = s u := (hold x u).mp e
      have u0 : (u : ℕ) ≠ 0 := fun c => x0 (by rw [xu, c])
      have : ¬p - 1 < (u : ℕ) := by omega
      simp [u0, this]

lemma prefix_before (m : ℕ → ℕ) (u : Fin p) : prefixCap p (fun v => m v) u = before m u := by
  rw [prefixCap, before, Fin.sum_univ_eq_sum_range (fun k => if k < (u : ℕ) then m k else 0) p, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega

omit [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] in
lemma laid_inSlots (n : Fin p → ℕ) (f : ℕ → α) :
    laid n who f = inSlots who fun u => (List.range (n u)).map fun j => f (prefixCap p n u + j) := by
  funext x; unfold laid inSlots; cases who x <;> rfl

omit [DecidableEq ι] [LT ι] [DecidableLT ι] [Fintype ι] in
lemma gathered_none (m : ℕ → ℕ) : gathered who m 0 = laid (fun u => m u) who id := by
  rw [laid_inSlots, gathered]
  congr 1; funext u
  simp only [prefix_before, id]
  by_cases u0 : (u : ℕ) = 0
  · simp [u0, before]
  · rw [ite_eq_right u0, ite_eq_left (Nat.pos_of_ne_zero u0)]

end Piles

end Shufflemath.HumanTime
