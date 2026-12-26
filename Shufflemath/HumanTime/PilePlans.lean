module

public import Shufflemath.HumanTime.Tables
public import Shufflemath.HumanTime.Squares
public import Shufflemath.HumanTime.BlockTable
public import Shufflemath.HumanTime.UpperBound
public import Shufflemath.HumanTime.Sizes

@[expose] public section

/-!
# Decks in `p` piles, dealt by a symmetric table

Everything about such a deck that does not depend on numbers.  A deck supplies its piles and table
(`Fits`), what its scripts cost (`Goes`), the traces of a round and what follows from them (`Rates`);
then `Rates.mixes` is the mixing rate of the ideal chain and `Fits.plan` turns pass counts into a
script.
-/

namespace Shufflemath.HumanTime.PilePlans

open FiniteDeck Finset Polynomial

variable (p : ℕ) (n : ℕ → ℕ) (T : ℕ → ℕ → ℕ)

/-- Pile `i` has `n i` cards. -/
abbrev sizes : Fin p → ℕ := fun i => n i

/-- Every pile has `p` slots, the first for itself and the others for packets cut off it. -/
abbrev Slot := Fin (p * p - 1 + 1)

def who (x : Slot p) : Option (Fin p) :=
  if h : (x : ℕ) % p = 0 ∧ (x : ℕ) / p < p then some ⟨x / p, h.2⟩ else none

def slot (u : Fin p) : Slot p := .ofNat _ (u * p)

def starts : List (Action ℕ) := (List.range (p - 1)).map fun i => .cut (i * p) ((i + 1) * p) (n i)

def ends : List (Action ℕ) := (List.range (p - 1)).map fun i => .stack 0 ((i + 1) * p)

def start : Script (Slot p) := onSlots _ (starts p n)

def route : Script (Slot p) := onSlots _ (tableRoute p T)

def finish : Script (Slot p) := onSlots _ (ends p)

/-- Sizes of the piles between phases. -/
def full (x : Slot p) : ℕ := if (x : ℕ) % p = 0 ∧ (x : ℕ) / p < p then n (x / p) else 0

/-- The script with phases `r`, `rs`. -/
def script (r : Fin p → ℕ) (rs : List (Fin p → ℕ)) : Script (Slot p) :=
  start p n ++ deals (slot p) (route p T) (finish p) r rs

variable {p n T}

/-- What the kernel checks of the piles and the table `T`: place `x` is in pile `pl x`, its card was
at place `source x` before the route, and junctions of slices have deviation at most `v`. -/
structure Fits (N p : ℕ) (n pl : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (source : ℕ → ℕ) (v : ℚ) : Prop where
  size : ∑ i, sizes p n i = N
  two : ∀ i : Fin p, 2 ≤ n i
  place : ∀ i : Fin p, ∀ j : Fin (n i), pl (prefixCap p (sizes p n) i + j) = i
  pl_lt : ∀ x < N, pl x < p
  holds : ∀ x u, who p x = some u ↔ x = slot p u
  still : (start p n).Still ∧ (route p T).Still ∧ (finish p).Still
  start_eq : (start p n).move (newDeck N 0) = laid (sizes p n) (who p) id
  route_eq : (route p T).move (laid (sizes p n) (who p) id) = laid (sizes p n) (who p) source
  finish_eq : (finish p).move (laid (sizes p n) (who p) id) = onePile 0 (List.range N)
  lt : ∀ x < N, source x < N
  twice : ∀ x < N, source (source x) = x
  pairs : ∀ i j : Fin p, #(univ.filter fun x : Fin N => pl (source x) = i ∧ pl x = j) = T i j
  symm : ∀ i j : Fin p, T i j = T j i
  row : ∀ i : Fin p, ∑ j : Fin p, T i j = n i
  v0 : 0 < v
  var : ∀ i : Fin p, meetVar (fun j : Fin (n i) =>
    (⟨pl (source (prefixCap p (sizes p n) i + j)) % p, Nat.mod_lt _ i.pos⟩ : Fin p)) ≤ v ^ 2

/-- The start, a route and the end are legal and sum to `t₀`, `t` and `t₁`. -/
structure Goes {A : Type*} [AddCommMonoid A] (N cap p : ℕ) (n : ℕ → ℕ) (T : ℕ → ℕ → ℕ)
    (f : Action (Slot p) → (Slot p → ℕ) → A) (t₀ t t₁ : A) : Prop where
  small : ∀ i : Fin p, n i ≤ cap
  start_runs : (start p n).Runs cap f (onlySize 0 N) (full p n) t₀
  route_runs : (route p T).Runs cap f (full p n) (full p n) t
  finish_runs : (finish p).Runs cap f (full p n) ((finish p).after (full p n)) t₁
  one : ∀ i ≠ 0, (finish p).after (full p n) i = 0

/-- Change of quantity, as in `Script.Runs.map`. -/
lemma Goes.map {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] {N cap : ℕ}
    {f : Action (Slot p) → (Slot p → ℕ) → A} {g : Action (Slot p) → (Slot p → ℕ) → B} {t₀ t t₁ : A}
    (go : Goes N cap p n T f t₀ t t₁) (φ : A →+ B) (e : ∀ a s, Action.Ok cap a s → g a s = φ (f a s)) :
    Goes N cap p n T g (φ t₀) (φ t) (φ t₁) :=
  ⟨go.small, go.start_runs.map φ e, go.route_runs.map φ e, go.finish_runs.map φ e, go.one⟩

section

variable {N : ℕ} {pl source : ℕ → ℕ} {v : ℚ} (F : Fits N p n pl T source v)
include F

/-- The pile of a place. -/
def Fits.pile (x : Fin N) : Fin p := ⟨pl x, F.pl_lt x x.isLt⟩

lemma Fits.pile_posn (i : Fin p) (j : Fin (sizes p n i)) : F.pile (posn F.size i j) = i :=
  Fin.ext (F.place i j)

theorem Fits.exists_deals : ∃ K : Deck N, (∀ x : Fin N, (K x : ℕ) = source x) ∧
    Deals N (sizes p n) (who p) (slot p) 0 0 (start p n) (route p T) (finish p) K := by
  have nodup : ((List.range N).map (source)).Nodup :=
    List.Nodup.map_on (fun x hx y hy e => by
      rw [← F.twice x (List.mem_range.mp hx), e, F.twice y (List.mem_range.mp hy)]) List.nodup_range
  obtain ⟨K, hK⟩ := exists_shift F.lt nodup
  refine ⟨K, fun x => by simpa [card] using hK x x.isLt,
    ⟨F.holds, F.still, F.start_eq, ?_, F.finish_eq⟩⟩
  rw [laid_congr F.size hK, F.route_eq]

variable {K : Deck N} (hK : ∀ x : Fin N, (K x : ℕ) = source x)
include hK

lemma Fits.involution : K * K = 1 := by
  ext x
  rw [Equiv.Perm.mul_apply, hK, hK, F.twice x x.isLt]; rfl

lemma Fits.room_pairs (i j : Fin p) : room (fun x => (F.pile (K x), F.pile x)) (i, j) = T i j := by
  rw [← F.pairs, room]
  refine congrArg Finset.card (filter_congr fun x _ => ?_)
  simp [Prod.ext_iff, Fin.ext_iff, Fits.pile, hK]

lemma Fits.room_pile (i : Fin p) : room F.pile i = sizes p n i := by
  have : room F.pile i = ∑ j, room (fun x => (F.pile (K x), F.pile x)) (j, i) := by
    rw [room, Finset.card_eq_sum_card_fiberwise (f := fun x => F.pile (K x)) (t := univ)
      fun _ _ => mem_univ _]
    refine sum_congr rfl fun j _ => congrArg Finset.card ?_
    ext x; simp [Prod.ext_iff, and_comm]
  rw [this, sizes, ← F.row i]
  exact sum_congr rfl fun j _ => by rw [F.room_pairs hK, F.symm]

lemma Fits.trace_le (p0 : 0 < p) (S : Finset (Fin N)) : TraceLe (round F.pile K) S
    (total univ (weight (sizes p n) fun i j : Fin p => T i j) #S / orders (sizes p n) - 1) :=
  trace_table (F.involution hK) (F.room_pile hK) (F.room_pairs hK) F.symm ⟨0, p0⟩ S

/-- The deviation at the junctions behind a route. -/
lemma Fits.junctions (i : Fin p) : junctionVar (origin F.size K F.pile i) ≤ v ^ 2 := by
  have o : origin F.size K F.pile i = fun j : Fin (n i) =>
      (⟨pl (source (prefixCap p (sizes p n) i + j)) % p, Nat.mod_lt _ i.pos⟩ : Fin p) := by
    funext j
    apply Fin.ext
    have lt := F.pl_lt _ (K (posn F.size i j)).isLt
    simp only [origin, Fits.pile]
    rw [hK] at lt ⊢
    exact (Nat.mod_eq_of_lt lt).symm
  rw [o, junctionVar_eq]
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

/-- Numbers from which the mixing rate follows.  `tr J` bounds the trace on `J` cards.  It bounds
squared eigenvalues of clean statistics of `k` cards through any `J ≥ k`, here `J = via k`: by `ev k`
for `k ≤ low`, and by `evHigh` for more, through copies (`mid`) or, if at most `cap` cards are free,
through the table of dimensions (`cols`, where `want J` quarter bits are enough for `J` cards).
`far k` bounds the distance after `k` routes. -/
structure Rates (N p : ℕ) (n : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (Js : List ℕ) (tr ev : ℕ → ℚ) (via want : ℕ → ℕ)
    (evHigh : ℚ) (low cap : ℕ) (far : ℕ → ℚ) : Prop where
  piles : 2 ≤ p
  room : 2 * cap ≤ N
  tr_ok : ∀ J ∈ Js, (total univ (weight (sizes p n) fun i j : Fin p => T i j) J : ℚ) /
    orders (sizes p n) - 1 ≤ tr J
  all : N ∈ Js
  via_ok : ∀ k ∈ Icc 1 N, via k ∈ Js ∧ k ≤ via k ∧ via k ≤ N
  one : ∀ k ∈ Icc 1 low, k ∈ Js
  few : ∀ k ∈ Icc 1 low, 0 ≤ ev k ∧
    tr (via k) * overlapD N (via k) k * k.factorial ≤ ev k * (via k).descFactorial k
  high0 : 0 ≤ evHigh
  mid : ∀ k ∈ Ioc low (N - cap - 1), k * (via k - k) ≤ (N - k) ^ 2 ∧
    tr (via k) * (via k - k + 1 : ℕ) * k.factorial ≤ evHigh * (via k).descFactorial k
  want_ok : ∀ J ∈ Js, tr J ^ 4 ≤ evHigh ^ 4 * 2 ^ want J
  cols : BlockTable.run N p (fun c A =>
    Nat.ble (want (via (N - c))) (BlockTable.look A (via (N - c)))) cap 0 (BlockTable.none N) = true
  far_ok : ∀ k, 1 ≤ far k ∨ 0 < k ∧ 0 ≤ far k ∧
    ∑ j ∈ Icc 1 low, (N.descFactorial j / j.factorial : ℚ) * (ev j ^ (k - 1) * tr j) +
      evHigh ^ (k - 1) * tr N ≤ (2 * far k) ^ 2

/-! The numbers come as lists. -/

def scaled (x : ℕ × ℕ) : ℚ := x.1 / 10 ^ x.2

def trOf (traces : List (ℕ × ℕ × ℕ × ℕ)) (J : ℕ) : ℚ := scaled ((traces.lookup J).getD (0, 0, 0)).2

def wantOf (traces : List (ℕ × ℕ × ℕ × ℕ)) (J : ℕ) : ℕ := ((traces.lookup J).getD (0, 0, 0)).1

def evOf (eigens : List (ℕ × ℕ)) (k : ℕ) : ℚ := scaled (eigens.getD k (0, 0))

def viaOf (low : ℕ) (viaLow viaHigh : List ℕ) (k : ℕ) : ℕ :=
  if k ≤ low then viaLow.getD k 0 else viaHigh.getD (k / 10) 0

theorem Rates.mixes {N : ℕ} {pl source : ℕ → ℕ} {v : ℚ} (F : Fits N p n pl T source v) {K : Deck N}
    (hK : ∀ x : Fin N, (K x : ℕ) = source x) {Js : List ℕ} {tr ev : ℕ → ℚ}
    {via want : ℕ → ℕ} {evHigh : ℚ} {low cap : ℕ} {far : ℕ → ℚ}
    (R : Rates N p n T Js tr ev via want evHigh low cap far) : Mixes F.size K far := by
  have fair := round_fair (u := F.pile) (F.involution hK)
  have trace : ∀ S : Finset (Fin N), #S ∈ Js → TraceLe (round F.pile K) S (tr #S : ℚ) := by
    intro S hS s
    refine (F.trace_le hK (two_pos.trans_le R.piles) S s).trans ?_
    have := (Rat.cast_le (K := ℝ)).mpr (R.tr_ok _ hS)
    push_cast at this ⊢
    exact this
  have allN : TraceLe (round F.pile K) univ (tr N : ℚ) := by
    have := trace univ (by rw [card_univ, Fintype.card_fin]; exact R.all)
    rwa [card_univ, Fintype.card_fin] at this
  have ev0 : ∀ k, 0 ≤ ((if k ∈ Icc 1 low then ev k else 0 : ℚ) : ℝ) := fun k => by
    split_ifs with h
    · exact_mod_cast (R.few k h).1
    · simp
  have choose : ∀ S : Finset (Fin N), S.Nonempty → ∃ J : Finset (Fin N), #J = via #S := by
    intro S hS
    have SN : #S ≤ N := by simpa using card_le_univ S
    obtain ⟨J, -, hJ⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := via #S) (by
      rw [card_univ, Fintype.card_fin]; exact (R.via_ok _ (mem_Icc.mpr ⟨card_pos.mpr hS, SN⟩)).2.2)
    exact ⟨J, hJ⟩
  have lowB : ∀ (a : ℝ) (S : Finset (Fin N)), #S ∈ Icc 1 low →
      Module.End.eigenspace (round F.pile K) a ⊓ cleans S ≠ ⊥ →
      a ^ 2 ≤ ((if #S ∈ Icc 1 low then ev #S else 0 : ℚ) : ℝ) := by
    intro a S hS ne
    obtain ⟨-, num⟩ := R.few _ hS
    obtain ⟨mem, le, -⟩ := R.via_ok _ (mem_Icc.mpr ⟨(mem_Icc.mp hS).1, by simpa using card_le_univ S⟩)
    rw [ite_eq_left hS]
    obtain ⟨J, hJ⟩ := choose S (card_pos.mp (mem_Icc.mp hS).1)
    have b := fair.eigen_low (by rw [hJ]; exact le) (trace J (hJ ▸ mem)) ne
    rw [hJ, overlap_eq] at b
    have num := (Rat.cast_le (K := ℝ)).mpr num
    push_cast [Nat.descFactorial_eq_factorial_mul_choose] at num
    have f0 : (0 : ℝ) < (#S).factorial := by positivity
    have c0 : (0 : ℝ) < (via #S).choose #S := by exact_mod_cast Nat.choose_pos le
    refine le_of_mul_le_mul_right (b.trans ?_) c0
    refine le_of_mul_le_mul_right ?_ f0
    linarith
  have highB : ∀ (a : ℝ) (S : Finset (Fin N)), low < #S →
      Module.End.eigenspace (round F.pile K) a ⊓ cleans S ≠ ⊥ → a ^ 2 ≤ (evHigh : ℚ) := by
    intro a S hS ne
    have SN : #S ≤ N := by simpa using card_le_univ S
    obtain ⟨mem, le, leN⟩ := R.via_ok #S (mem_Icc.mpr ⟨by omega, SN⟩)
    obtain ⟨J, hJ⟩ := choose S (card_pos.mp (by omega))
    by_cases a0 : a = 0
    · rw [a0]; simpa using R.high0
    by_cases h : #S ≤ N - cap - 1
    · obtain ⟨side, num⟩ := R.mid #S (mem_Ioc.mpr ⟨hS, h⟩)
      have b := fair.eigen_low (by rw [hJ]; exact le) (trace J (hJ ▸ mem)) ne
      rw [hJ] at b
      have t0 : (0 : ℝ) ≤ (tr (via #S) : ℚ) := by
        have := trace J (hJ ▸ mem) ∅
        rwa [sum_empty, hJ] at this
      have b := b.trans (mul_le_mul_of_nonneg_left (overlap_le' le leN side) t0)
      have num := (Rat.cast_le (K := ℝ)).mpr num
      push_cast [Nat.descFactorial_eq_factorial_mul_choose, le] at num
      have f0 : (0 : ℝ) < (#S).factorial := by positivity
      have c0 : (0 : ℝ) < (via #S).choose #S := by exact_mod_cast Nat.choose_pos le
      refine le_of_mul_le_mul_right (b.trans ?_) c0
      refine le_of_mul_le_mul_right ?_ f0
      linarith
    · have col : ∀ f ∈ Module.End.eigenspace (round F.pile K) a, Coloured F.pile f := by
        intro f hf π hπ σ
        have ev := Module.End.mem_eigenspace_iff.mp hf
        have : f = a⁻¹ • round F.pile K f := by
          rw [ev, smul_smul, inv_mul_cancel₀ a0, one_smul]
        rw [this, Pi.smul_apply, Pi.smul_apply, round_coloured K f π hπ]
      have cc : N - #S ≤ cap := by omega
      have b := fair.eigen_top (BlockTable.grows R.piles R.room) cc col (by rw [hJ]; exact le)
        (by omega) (trace J (hJ ▸ mem)) ne
      have look := Nat.le_of_ble_eq_true (BlockTable.run_all R.cols (N - #S) cc)
      rw [Nat.sub_sub_self SN] at look
      rw [hJ] at b
      have num := (Rat.cast_le (K := ℝ)).mpr (R.want_ok _ mem)
      push_cast at num
      have r0 : 0 < BlockTable.root := one_pos.trans_le BlockTable.root_ge
      have e0 : (0 : ℝ) ≤ evHigh := by exact_mod_cast R.high0
      have t : ((tr (via #S) : ℚ) : ℝ) ≤ evHigh * BlockTable.root ^ want (via #S) := by
        refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
        rwa [mul_pow, ← pow_mul, mul_comm (want _), pow_mul, BlockTable.root_pow]
      refine le_of_mul_le_mul_right ((b.trans t).trans ?_) (pow_pos r0 _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ BlockTable.root_ge look) e0
  refine mixes_of_round (u := F.pile) _ F.pile_posn (F.involution hK) fun k => ?_
  refine (R.far_ok k).imp id fun ⟨k0, f0, num⟩ => ⟨k0, ?_⟩
  have b := fair.modes_le (t := fun j => (tr j : ℚ)) low (k - 1) ev0
    (by exact_mod_cast R.high0) (fun S hS => trace S (R.one _ hS)) allN lowB highB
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

/-- An upper bound for `½ √(∏ (1 + y²) - 1)` without a root: by the means of `t` and `(∏ - 1) / t`, sharp for
equal `y` and `c² = p`. -/
def mixed (c : ℚ) (y : Fin p → ℚ) : ℚ :=
  let t := (∑ u, y u) / c
  ((∏ u, (1 + y u ^ 2) - 1) / t + t) / 4

lemma mixed_ok {c : ℚ} (hc : 0 < c) {y : Fin p → ℚ} (hy : ∀ u, 0 ≤ y u) :
    0 ≤ mixed c y ∧ ∏ u, (1 + y u ^ 2) ≤ 1 + 4 * mixed c y ^ 2 := by
  have P : 1 ≤ ∏ u, (1 + y u ^ 2) := 
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun u _ => by
      have := sq_nonneg (y u); linarith
  have t0 : 0 ≤ (∑ u, y u) / c := div_nonneg (Finset.sum_nonneg fun u _ => hy u) hc.le
  unfold mixed
  set P' := ∏ u, (1 + y u ^ 2) with hP
  dsimp only
  rcases t0.eq_or_lt with z | pos
  · have s0 : ∑ u, y u = 0 := by
      rcases div_eq_zero_iff.mp z.symm with a | a
      · exact a
      · exact absurd a hc.ne'
    have y0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hy u).mp s0
    have : P' = 1 := by rw [hP]; exact Finset.prod_eq_one fun u hu => by rw [y0 u hu]; norm_num
    rw [this, ← z]; norm_num
  · set t := (∑ u, y u) / c
    refine ⟨by have := div_nonneg (sub_nonneg.mpr P) pos.le; positivity, ?_⟩
    have e : (P' - 1) / t * t = P' - 1 := div_mul_cancel₀ _ pos.ne'
    nlinarith [sq_nonneg ((P' - 1) / t - t)]

/-- `x` bounds the root mean square error of `r` passes over `s` cards, in full and behind a route. -/
def Deviates (s : ℕ) (v : ℚ) (x : ℚ × ℚ) (r : ℕ) : Prop :=
  0 ≤ x.1 ∧ meanSq s (2 ^ r) (allOrders s (2 ^ r)) ≤ x.1 ^ 2 ∧ s * v / (2 * 2 ^ r) ≤ x.2 ∧
    meanSq s (2 ^ r) (secondOrder s (2 ^ r)) ≤ (x.2 - s * v / (2 * 2 ^ r)) ^ 2

instance (s : ℕ) (v : ℚ) (x : ℚ × ℚ) (r : ℕ) : Decidable (Deviates s v x r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Errors of a phase, from root mean squares `x` for a pile size and a number of passes. -/
def err (n : ℕ → ℕ) (c : ℚ) (x : ℕ × ℕ → ℚ × ℚ) (r : Fin p → ℕ) : ℚ × ℚ :=
  (mixed c fun u : Fin p => (x (n u, r u)).1, mixed c fun u : Fin p => (x (n u, r u)).2)

attribute [local irreducible] meanSq in
/-- A plan: phases `r`, `rs` reach `ε`, and any quantity `g` that depends on pile sizes only sums to
the start, the phases, the routes and the end. -/
theorem Fits.plan {A : Type*} [AddCommMonoid A] {N cap : ℕ} {pl source : ℕ → ℕ} {v : ℚ}
    (F : Fits N p n pl T source v) {f : Action (Slot p) → (Slot p → ℕ) → A} {t₀ t t₁ : A}
    (go : Goes N cap p n T f t₀ t t₁) {g : Action (Slot p) → (Slot p → List (Option ℕ)) → A}
    (fg : ∀ a D, g a D = f a (Script.lens D)) {far : ℕ → ℚ}
    (mix : ∀ K : Deck N, (∀ x : Fin N, (K x : ℕ) = source x) → Mixes F.size K far)
    {c : ℚ} (hc : 0 < c) {e : ℕ × ℕ → ℚ × ℚ} {used : List (ℕ × ℕ)}
    (ok : ∀ x ∈ used, Deviates x.1 v (e x) x.2)
    {r : Fin p → ℕ} {rs : List (Fin p → ℕ)} {ε : ℚ}
    (mem : ∀ x ∈ r :: rs, ∀ u : Fin p, (n u, x u) ∈ used)
    (tv : planTV far ((r :: rs).map (err n c e)) ≤ ε) :
    (script p n T r rs).Plays cap N 0 0 ∧ (script p n T r rs).tv N 0 0 ≤ ε ∧
      (script p n T r rs).total g (newView N 0) =
        t₀ + (((r :: rs).map (phaseSum f (slot p) (full p n))).sum + rs.length • t + t₁) := by
  obtain ⟨K, hK, D⟩ := F.exists_deals
  have at' : ∀ u, full p n (slot p u) = n u := fun u => by
    have := (F.holds (slot p u) u).mpr rfl
    unfold who at this
    split_ifs at this with h
    rw [full, ite_eq_left h]
    exact congrArg n (congrArg Fin.val (Option.some.inj this))
  obtain ⟨h, sum⟩ := (go.start_runs.append
    (deals_run (fun u => by rw [at']; exact ⟨F.two u, go.small u⟩) go.route_runs go.finish_runs r rs)).plays
    fg go.one
  have pos : ∀ u : Fin p, 0 < n u := fun u => two_pos.trans_le (F.two u)
  refine ⟨h, (D.tv_le F.size (mix K hK) (e := err n c e) (fun x hx => ?_) h).trans (Rat.cast_le.mpr tv), sum⟩
  have ok := fun u => ok _ (mem x hx u)
  have one := mixed_ok hc fun u => (ok u).1
  have two := mixed_ok hc fun u => (div_nonneg (mul_nonneg (Nat.cast_nonneg _) F.v0.le)
    (by positivity)).trans (ok u).2.2.1
  refine ⟨phase_squares F.size pos (fun u => (ok u).2.1) one.1 one.2,
    behind_squares F.size F.pile_posn K pos F.v0.le (F.junctions hK)
      (z := fun u : Fin p => (e (n u, x u)).2 - n u * v / (2 * 2 ^ x u))
      (fun u => sub_nonneg.mpr (ok u).2.2.1) (fun u => (ok u).2.2.2) two.1 ?_⟩
  exact (Finset.prod_congr rfl fun u _ => by rw [add_sub_cancel]).trans_le two.2

/-- The same by counts, for any constant prices. -/
theorem reached {N : ℕ} {r : Fin p → ℕ} {rs : List (Fin p → ℕ)} {ε : ℚ} {cap : ℕ}
    {s k : ℕ × ℕ × ℕ × ℕ} (h : (script p n T r rs).Plays cap N 0 0 ∧ (script p n T r rs).tv N 0 0 ≤ ε ∧
      (script p n T r rs).total Action.tally (newView N 0) = s) (e : s = k) : (script p n T r rs).Reaches cap N ε k :=
  ⟨h.1, h.2.1, h.2.2.trans e⟩

end Shufflemath.HumanTime.PilePlans
