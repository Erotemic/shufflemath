module

public import Shufflemath.HumanTime.Tables
public import Shufflemath.HumanTime.ManySlices
public import Shufflemath.HumanTime.Blocks
public import Shufflemath.HumanTime.UpperBound
public import Shufflemath.HumanTime.Sizes

@[expose] public section

/-!
# Decks in `p` piles of 50 cards, dealt by a symmetric table

Everything about such a deck that does not depend on numbers.  A deck supplies its table (`Fits`),
the traces of a round and what follows from them (`Rates`); then `Rates.mixes` is the mixing
rate of the ideal chain and `Fits.reach` turns pass counts into a script.
-/

namespace Shufflemath.HumanTime.EvenPiles

open FiniteDeck Finset Polynomial

variable (p : ℕ) (T : ℕ → ℕ → ℕ)

abbrev sizes : Fin p → ℕ := fun _ => 50

/-- Every pile has `p` slots, the first for itself and the others for packets cut off it. -/
abbrev Slot := Fin (p * p - 1 + 1)

def who (x : Slot p) : Option (Fin p) := if h : (x : ℕ) % p = 0 ∧ (x : ℕ) / p < p then some ⟨x / p, h.2⟩ else none

def slot (u : Fin p) : Slot p := .ofNat _ (u * p)

def start : Script (Slot p) := onSlots _ ((List.range (p - 1)).map fun i => .cut (i * p) ((i + 1) * p) 50)

def route : Script (Slot p) := onSlots _ (tableRoute p T)

def finish : Script (Slot p) := onSlots _ ((List.range (p - 1)).map fun i => .stack 0 ((i + 1) * p))

/-- Sizes of the piles between phases. -/
def full (x : Slot p) : ℕ := if (x : ℕ) % p = 0 ∧ (x : ℕ) / p < p then 50 else 0

/-- The script with phases `r`, `rs`. -/
def script (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) : Script (Slot p) :=
  start p ++ deals (slot p) (route p T) (finish p) r rs

variable {p T}

/-- What the kernel checks of `p` piles of 50 and the table `T`: the card at place `x` was at place
`source x` before the route, junctions of slices have deviation at most `v`, and a route carries
`M` packets past other piles. -/
structure Fits (N p : ℕ) (T : ℕ → ℕ → ℕ) (source : ℕ → ℕ) (v : ℚ) (M : ℕ) : Prop where
  size : p * 50 = N
  holds : ∀ x u, who p x = some u ↔ x = slot p u
  still : (start p).Still ∧ (route p T).Still ∧ (finish p).Still
  start_eq : (start p).move (newDeck N 0) = laid (sizes p) (who p) id
  route_eq : (route p T).move (laid (sizes p) (who p) id) = laid (sizes p) (who p) (source)
  finish_eq : (finish p).move (laid (sizes p) (who p) id) = onePile 0 (List.range N)
  lt : ∀ x < N, source x < N
  twice : ∀ x < N, source (source x) = x
  pairs : ∀ i j : Fin p, #(univ.filter fun x : Fin N => source x / 50 = i ∧ (x : ℕ) / 50 = j) = T i j
  symm : ∀ i j : Fin p, T i j = T j i
  row : ∀ i : Fin p, ∑ j : Fin p, T i j = 50
  v0 : 0 < v
  start_runs : (start p).Runs 50 (onlySize 0 N) (full p) (0, p - 1, 0, 0)
  route_runs : (route p T).Runs 50 (full p) (full p) (0, p * (p - 1), p * (p - 1), M)
  finish_runs : (finish p).Runs 50 (full p) ((finish p).after (full p)) (0, 0, p - 1, 0)
  one : ∀ i ≠ 0, (finish p).after (full p) i = 0
  var : ∀ i : Fin p, junctionVar (fun j : Fin 50 =>
    (⟨source (50 * i + j) / 50 % p, Nat.mod_lt _ i.pos⟩ : Fin p)) ≤ v ^ 2

lemma sum_sizes {N : ℕ} (h : p * 50 = N) : ∑ i, sizes p i = N := by simpa using h

lemma cap_eq (v : Fin p) : prefixCap p (sizes p) v = 50 * v := by
  have : univ.filter (fun k : Fin p => k.val < v.val) = Iio v := by ext; simp
  rw [prefixCap, ← sum_filter, this, sum_const, Fin.card_Iio, smul_eq_mul, mul_comm]

section

variable {N : ℕ} {source : ℕ → ℕ} {v : ℚ} {M : ℕ} (F : Fits N p T source v M)

/-- The pile of a place. -/
def pile (h : p * 50 = N) (x : Fin N) : Fin p := ⟨x / 50, by have := x.isLt; omega⟩

lemma pile_posn (h : p * 50 = N) (i : Fin p) (j : Fin (sizes p i)) :
    pile h (posn (sum_sizes h) i j) = i := by
  apply Fin.ext
  have lt : (j : ℕ) < 50 := j.isLt
  simp only [pile, posn, cap_eq]
  omega

include F

theorem Fits.exists_deals : ∃ K : Deck N, (∀ x : Fin N, (K x : ℕ) = source x) ∧
    Deals N (sizes p) (who p) (slot p) 0 0 (start p) (route p T) (finish p) K := by
  have nodup : ((List.range N).map (source)).Nodup :=
    List.Nodup.map_on (fun x hx y hy e => by
      rw [← F.twice x (List.mem_range.mp hx), e, F.twice y (List.mem_range.mp hy)]) List.nodup_range
  obtain ⟨K, hK⟩ := exists_shift F.lt nodup
  refine ⟨K, fun x => by simpa [card] using hK x x.isLt,
    ⟨F.holds, F.still, F.start_eq, ?_, F.finish_eq⟩⟩
  rw [laid_congr (sum_sizes F.size) hK, F.route_eq]

variable {K : Deck N} (hK : ∀ x : Fin N, (K x : ℕ) = source x)
include hK

lemma Fits.involution : K * K = 1 := by
  ext x
  rw [Equiv.Perm.mul_apply, hK, hK, F.twice x x.isLt]; rfl

lemma Fits.room_pairs (i j : Fin p) :
    room (fun x => (pile F.size (K x), pile F.size x)) (i, j) = T i j := by
  rw [← F.pairs, room]
  refine congrArg Finset.card (filter_congr fun x _ => ?_)
  simp [Prod.ext_iff, Fin.ext_iff, pile, hK]

lemma Fits.room_pile (i : Fin p) : room (pile F.size) i = 50 := by
  have : room (pile F.size) i = ∑ j, room (fun x => (pile F.size (K x), pile F.size x)) (j, i) := by
    rw [room, Finset.card_eq_sum_card_fiberwise (f := fun x => pile F.size (K x)) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun j _ => congrArg Finset.card ?_
    ext x; simp [Prod.ext_iff, and_comm]
  rw [this, ← F.row i]
  exact sum_congr rfl fun j _ => by rw [F.room_pairs hK, F.symm]

lemma Fits.trace_le (p0 : 0 < p) (S : Finset (Fin N)) : TraceLe (round (pile F.size) K) S
    (total univ (weight 50 fun i j : Fin p => T i j) #S / (Nat.factorial 50 : ℝ) ^ (2 * p) - 1) :=
  trace_table (F.involution hK) (F.room_pile hK) (F.room_pairs hK) F.symm ⟨0, p0⟩ S

/-- Riffle errors behind a route cancel. -/
lemma Fits.behind : Behind (sum_sizes F.size) K (slicedSum (sizes p) v) := by
  refine sliced_phase (u := pile F.size) _ (pile_posn F.size) K (fun _ => by norm_num) F.v0 fun i => ?_
  have o : origin (sum_sizes F.size) K (pile F.size) i = fun j : Fin 50 =>
      (⟨source (50 * i + j) / 50 % p, Nat.mod_lt _ i.pos⟩ : Fin p) := by
    funext j
    apply Fin.ext
    have at' : (posn (sum_sizes F.size) i j : ℕ) = 50 * i + j := congrArg (· + (j : ℕ)) (cap_eq i)
    have lt : (K (posn (sum_sizes F.size) i j) : ℕ) / 50 < p := (pile F.size (K _)).isLt
    simp only [origin, pile]
    rw [hK, at'] at lt ⊢
    exact (Nat.mod_eq_of_lt lt).symm
  rw [o]
  exact F.var i

end

/-! ### The mixing rate -/

/-- `overlap` for the kernel. -/
def overlapD (u J q : ℕ) : ℚ := ∑ j ∈ range (min q (J - q) + 1),
  (q.descFactorial j * (J - q).descFactorial j : ℕ) / ((u - q).descFactorial j ^ 2 : ℕ)

lemma overlap_eq (u J q : ℕ) : overlap u J q = (overlapD u J q : ℝ) := by
  simp only [overlap, overlapD]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have : (j.factorial : ℝ) ≠ 0 := by positivity
  rw [mul_pow, mul_mul_mul_comm, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 this)]

/-- Numbers from which the mixing rate follows. `tr J` bounds the trace on `J` cards, `ev k` the
squared eigenvalues of clean statistics of `k ≤ low` cards, `evHigh` those of more, by one block
(`side`) or by many (`top`); `far k` bounds the distance after `k` routes. -/
structure Rates (N p : ℕ) (T : ℕ → ℕ → ℕ) (Js : List ℕ) (tr ev : ℕ → ℚ) (best : ℕ → ℕ) (evHigh : ℚ)
    (low cap : ℕ) (D : ℕ → ℕ) (far : ℕ → ℚ) : Prop where
  pos : 0 < p
  tr_ok : ∀ J ∈ Js, (total univ (weight 50 fun i j : Fin p => T i j) J : ℚ) /
    (Nat.factorial 50 : ℚ) ^ (2 * p) - 1 ≤ tr J
  all : N ∈ Js
  few : ∀ k ∈ Icc 1 low, k ∈ Js ∧ best k ∈ Js ∧ k ≤ best k ∧ best k ≤ N ∧ 0 ≤ ev k ∧
    tr (best k) * overlapD N (best k) k * k.factorial ≤ ev k * (best k).descFactorial k
  high0 : 0 ≤ evHigh
  side : ∀ k ∈ Ioc low (N - cap - 1), tr N * (min k (N - k) + 1) * (min k (N - k)).factorial ≤
    evHigh * (N - k + min k (N - k)).descFactorial (min k (N - k))
  grows : Grows N p cap D
  top : tr N ≤ evHigh * D N
  far_ok : ∀ k, 1 ≤ far k ∨ 0 < k ∧ 0 ≤ far k ∧
    ∑ j ∈ Icc 1 low, (N.descFactorial j / j.factorial : ℚ) * (ev j ^ (k - 1) * tr j) +
      evHigh ^ (k - 1) * tr N ≤ (2 * far k) ^ 2

theorem Rates.mixes {N : ℕ} {source : ℕ → ℕ} {v : ℚ} {M : ℕ}
    (F : Fits N p T source v M) {K : Deck N}
    (hK : ∀ x : Fin N, (K x : ℕ) = source x) {Js : List ℕ} {tr ev : ℕ → ℚ} {best : ℕ → ℕ}
    {evHigh : ℚ} {low cap : ℕ} {D : ℕ → ℕ} {far : ℕ → ℚ}
    (R : Rates N p T Js tr ev best evHigh low cap D far) : Mixes (sum_sizes F.size) K far := by
  have fair := round_fair (u := pile F.size) (F.involution hK)
  have trace : ∀ S : Finset (Fin N), #S ∈ Js → TraceLe (round (pile F.size) K) S (tr #S : ℚ) := by
    intro S hS s
    refine (F.trace_le hK R.pos S s).trans ?_
    have := (Rat.cast_le (K := ℝ)).mpr (R.tr_ok _ hS)
    push_cast at this ⊢
    exact this
  have allN : TraceLe (round (pile F.size) K) univ (tr N : ℚ) := by
    have := trace univ (by rw [card_univ, Fintype.card_fin]; exact R.all)
    rwa [card_univ, Fintype.card_fin] at this
  have ev0 : ∀ k, 0 ≤ ((if k ∈ Icc 1 low then ev k else 0 : ℚ) : ℝ) := fun k => by
    split_ifs with h
    · exact_mod_cast (R.few k h).2.2.2.2.1
    · simp
  have lowB : ∀ (a : ℝ) (S : Finset (Fin N)), #S ∈ Icc 1 low →
      Module.End.eigenspace (round (pile F.size) K) a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ ((if #S ∈ Icc 1 low then ev #S else 0 : ℚ) : ℝ) := by
    intro a S hS ne
    obtain ⟨-, mem, le, leN, -, num⟩ := R.few _ hS
    rw [ite_eq_left hS]
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := best #S) (by
      rwa [card_univ, Fintype.card_fin])
    have b := fair.eigen_low (by rw [hJ]; exact le) (trace J (hJ ▸ mem)) ne
    rw [hJ, overlap_eq] at b
    have num := (Rat.cast_le (K := ℝ)).mpr num
    push_cast [Nat.descFactorial_eq_factorial_mul_choose] at num
    have f0 : (0 : ℝ) < (#S).factorial := by positivity
    have c0 : (0 : ℝ) < (best #S).choose #S := by exact_mod_cast Nat.choose_pos le
    refine le_of_mul_le_mul_right (b.trans ?_) c0
    refine le_of_mul_le_mul_right ?_ f0
    linarith
  have highB : ∀ (a : ℝ) (S : Finset (Fin N)), low < #S →
      Module.End.eigenspace (round (pile F.size) K) a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ (evHigh : ℚ) := by
    intro a S hS ne
    have SN : #S ≤ N := by simpa using card_le_univ S
    by_cases a0 : a = 0
    · rw [a0]; simpa using R.high0
    by_cases h : #S ≤ N - cap - 1
    · have num := R.side #S (mem_Ioc.mpr ⟨hS, h⟩)
      set q := min #S (N - #S)
      have e : N - (#S - q) = N - #S + q := by have : q ≤ #S := min_le_left _ _; omega
      have b := fair.eigen_high (q := q) (min_le_left _ _) SN allN ne
      rw [e] at b
      have t0 : (0 : ℝ) ≤ (tr N : ℚ) := by simpa using allN ∅
      have b := b.trans (mul_le_mul_of_nonneg_left (overlap_le (min_le_right _ _)) t0)
      have num := (Rat.cast_le (K := ℝ)).mpr num
      push_cast [Nat.descFactorial_eq_factorial_mul_choose] at num
      have f0 : (0 : ℝ) < q.factorial := by positivity
      have c0 : (0 : ℝ) < (N - #S + q).choose q := by exact_mod_cast Nat.choose_pos (by omega)
      refine le_of_mul_le_mul_right (b.trans ?_) c0
      refine le_of_mul_le_mul_right ?_ f0
      linarith
    · have col : ∀ f ∈ Module.End.eigenspace (round (pile F.size) K) a, Coloured (pile F.size) f := by
        intro f hf π hπ σ
        have ev := Module.End.mem_eigenspace_iff.mp hf
        have : f = a⁻¹ • round (pile F.size) K f := by
          rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
        rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured K f π hπ]
      have b := fair.eigen_top R.grows col (S := S) (by omega) allN ne
      have num := (Rat.cast_le (K := ℝ)).mpr R.top
      push_cast at num
      by_cases D0 : (D N : ℝ) = 0
      · -- then the trace of everything vanishes
        have z : (tr N : ℝ) ≤ 0 := by rw [D0, mul_zero] at num; exact num
        have one := allN.all {a}
        rw [sum_singleton] at one
        have dim : (1 : ℝ) ≤ Module.finrank ℝ (Module.End.eigenspace (round (pile F.size) K) a) := by
          have : Module.End.eigenspace (round (pile F.size) K) a ≠ ⊥ := fun z => ne (by rw [z, bot_inf_eq])
          exact_mod_cast Submodule.one_le_finrank_iff.mpr this
        have : 0 < a ^ 2 := by positivity
        nlinarith
      · have : (0 : ℝ) < D N := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm D0)
        exact le_of_mul_le_mul_right (b.trans num) this
  refine mixes_of_round (u := pile F.size) _ (pile_posn F.size) (F.involution hK) fun k => ?_
  refine (R.far_ok k).imp id fun ⟨k0, f0, num⟩ => ⟨k0, ?_⟩
  have b := fair.modes_le (t := fun j => (tr j : ℚ)) low (k - 1) ev0
    (by exact_mod_cast R.high0) (fun S hS => trace S (R.few _ hS).1) allN lowB highB
  rw [Nat.sub_add_cancel k0] at b
  have num := (Rat.cast_le (K := ℝ)).mpr num
  push_cast at num
  have same : ∑ j ∈ Icc 1 low, (N.choose j : ℝ) *
      (((if j ∈ Icc 1 low then ev j else 0 : ℚ) : ℝ) ^ (k - 1) * (tr j : ℚ)) =
      ∑ j ∈ Icc 1 low, (N.descFactorial j / j.factorial : ℝ) * ((ev j : ℝ) ^ (k - 1) * tr j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left hj, Nat.descFactorial_eq_factorial_mul_choose]
    have : (j.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [mul_div_cancel_left₀ _ this]
  rw [same] at b
  have f0 : (0 : ℝ) ≤ (far k : ℚ) := by exact_mod_cast f0
  have := Real.sqrt_le_iff.mpr ⟨by linarith, b.trans num⟩
  linarith

/-! ### Scripts -/

/-- Errors of a phase, from bounds `e` for one pile. -/
def err (e : ℕ → ℚ × ℚ) (r : Fin p → ℕ) : ℚ × ℚ := (∑ u, (e (r u)).1, ∑ u, (e (r u)).2)

attribute [local irreducible] rifflePassTV slicedTV in
theorem Fits.reach {N : ℕ} {source : ℕ → ℕ} {v : ℚ} {M : ℕ}
    (F : Fits N p T source v M) {far : ℕ → ℚ} (far0 : ∀ k, 0 ≤ far k)
    (mix : ∀ K : Deck N, (∀ x : Fin N, (K x : ℕ) = source x) → Mixes (sum_sizes F.size) K far)
    {e : ℕ → ℚ × ℚ} {rs' : List ℕ} (ok : ∀ r ∈ rs', Covers 50 v (e r) r)
    {r : Fin p → ℕ} {rs : List (Fin p → ℕ)} {ε : ℚ} {t : ℕ × ℕ × ℕ × ℕ}
    (l l' : List (Fin p → ℕ)) (split : r :: rs = l ++ l')
    (mem : ∀ r ∈ l ++ l', ∀ u, r u ∈ rs')
    (tv : planTV far (l.map fun r => (err e r).1) (l'.map (err e)) ≤ ε)
    (tally : (0, p - 1, 0, 0) + ((((r :: rs).map fun r => ∑ u, r u).sum, 0, 0, 0) +
      rs.length • (0, p * (p - 1), p * (p - 1), M) + (0, 0, p - 1, 0)) = t) : Reaches 50 N ε t := by
  obtain ⟨K, hK, D⟩ := F.exists_deals
  have at' : ∀ u, full p (slot p u) = 50 := fun u => by
    have := (F.holds (slot p u) u).mpr rfl
    unfold who at this
    split_ifs at this with h
    exact ite_eq_left h
  obtain ⟨h, tally'⟩ := (F.start_runs.append
    (deals_run at' (by norm_num) le_rfl F.route_runs F.finish_runs r rs)).plays F.one
  refine ⟨_, _, h, (D.tv_le (sum_sizes F.size) (fun _ => by norm_num) (mix K hK) (F.behind hK) l l'
    split h).trans (Rat.cast_le.mpr (le_trans ?_ tv)), tally'.trans tally⟩
  refine planTV_mono (q := far) (Q := far) (e := sweepTV (sizes p)) (e' := slicedSum (sizes p) v)
    (E := err e) (fun k => ⟨far0 k, .inl le_rfl⟩) le_rfl l l' rfl fun r hr => ?_
  have sum : sweepTV (sizes p) r = ∑ u, rifflePassTV 50 (r u) := (Fin.sum_univ_def _).symm
  have sum' : slicedSum (sizes p) v r = ∑ u, slicedTV 50 v (r u) := (Fin.sum_univ_def _).symm
  have ok := fun u => ok _ (mem r hr u)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [sum]; exact Finset.sum_nonneg fun u _ => pass_nonneg (by norm_num) _
  · rw [sum]; exact Finset.sum_le_sum fun u _ => (ok u).1
  · rw [sum']; exact Finset.sum_nonneg fun u _ => sliced_nonneg _ F.v0.le _
  · rw [sum']; exact Finset.sum_le_sum fun u _ => (ok u).2

end Shufflemath.HumanTime.EvenPiles
