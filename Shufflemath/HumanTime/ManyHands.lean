module

public import Shufflemath.HumanTime.Transpose
public import Shufflemath.HumanTime.TwoHands

@[expose] public section

/-!
# Any fixed number of hands, both directions

A deck of `N` cards in `p` piles of `⌊N / p⌋` or `⌈N / p⌉ ≤ cap` cards: riffle all piles, transpose the blocks
(`transpose_moves`), and repeat.  The chain mixes at a rate that improves with the deck (`even_powers`), so for every `p` and `ε` a
fixed number of routes, `p² + 2`, is enough for all large decks (`many_hands`).
-/

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck

variable {N p q : ℕ}

/-! ### The transposition as a permutation of places -/

/-- Height `1 + q v + t` in pile `u` belongs to height `1 + q u + t` in pile `v`. -/
def otherPile (q : ℕ) (u : Fin p) (x : ℕ) : Fin p :=
  if h : 1 ≤ x ∧ x < 1 + p * q then ⟨(x - 1) / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩ else u

def otherHeight (q : ℕ) (u : Fin p) (x : ℕ) : ℕ := if 1 ≤ x ∧ x < 1 + p * q then 1 + (u * q + (x - 1) % q) else x

lemma block_lt (v : Fin p) {t : ℕ} (ht : t < q) : v * q + t < p * q :=
  calc _ < v * q + q := by omega
    _ = (v + 1) * q := by ring
    _ ≤ p * q := Nat.mul_le_mul_right _ v.isLt

/-- A height is in a block or not. -/
lemma height_cases (p : ℕ) {q : ℕ} (x : ℕ) : (∃ (v : Fin p) (t : ℕ), t < q ∧ x = 1 + (v * q + t)) ∨ ¬(1 ≤ x ∧ x < 1 + p * q) := by
  by_cases h : 1 ≤ x ∧ x < 1 + p * q
  · have q0 : 0 < q := Nat.pos_of_ne_zero fun c => by rw [c] at h; omega
    refine .inl ⟨⟨(x - 1) / q, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩, (x - 1) % q, Nat.mod_lt _ q0, ?_⟩
    have := Nat.div_add_mod' (x - 1) q
    simp only; omega
  · exact .inr h

lemma other_block (u v : Fin p) {t : ℕ} (ht : t < q) :
    otherPile q u (1 + (v * q + t)) = v ∧ otherHeight q u (1 + (v * q + t)) = 1 + (u * q + t) := by
  have lt := block_lt v ht
  have c : 1 ≤ 1 + (v * q + t) ∧ 1 + (v * q + t) < 1 + p * q := by omega
  have q0 : 0 < q := by omega
  constructor
  · rw [otherPile, dite_eq_left c]
    refine Fin.ext ?_
    simp only [Nat.add_sub_cancel_left]
    rw [mul_comm, Nat.mul_add_div q0, Nat.div_eq_of_lt ht, add_zero]
  · rw [otherHeight, ite_eq_left c, Nat.add_sub_cancel_left, mul_comm (v : ℕ), Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

lemma other_rest (u : Fin p) {x : ℕ} (h : ¬(1 ≤ x ∧ x < 1 + p * q)) : otherPile q u x = u ∧ otherHeight q u x = x :=
  ⟨dite_eq_right h, ite_eq_right h⟩

section Places

variable {n : Fin p → ℕ} (hs : ∑ i, n i = N)

/-- Places by pile and height. -/
noncomputable def places : (Σ u, Fin (n u)) ≃ Fin N := .ofBijective (fun s => posn hs s.1 s.2) <| by
  have sur : Surjective fun s : Σ u, Fin (n u) => posn hs s.1 s.2 := fun x => by
    obtain ⟨u, j, h⟩ := exists_posn hs x; exact ⟨⟨u, j⟩, h.symm⟩
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨sur, by simp [hs]⟩

/-- The pile of a place. -/
noncomputable def pileOf (x : Fin N) : Fin p := ((places hs).symm x).1

lemma places_posn (u : Fin p) (j : Fin (n u)) : (places hs).symm (posn hs u j) = ⟨u, j⟩ :=
  (places hs).symm_apply_apply ⟨u, j⟩

lemma pileOf_posn (u : Fin p) (j : Fin (n u)) : pileOf hs (posn hs u j) = u := by rw [pileOf, places_posn]

lemma room_pileOf (u : Fin p) : room (pileOf hs) u = n u := by
  rw [room, ← Fintype.card_fin (n u), ← card_univ]
  refine (card_bij (fun j _ => posn hs u j) (fun j _ => by simp [pileOf_posn]) (fun j _ j' _ h => ?_) fun x hx => ?_).symm
  · exact Fin.ext (by simpa [posn] using congrArg Fin.val h)
  · obtain ⟨v, j, rfl⟩ := exists_posn hs x
    have : v = u := by simpa [pileOf_posn] using hx
    subst this; exact ⟨j, mem_univ _, rfl⟩

lemma posn_congr {u v : Fin p} (h : u = v) {j : Fin (n u)} {j' : Fin (n v)} (hj : (j : ℕ) = j') :
    posn hs u j = posn hs v j' := by subst h; rw [Fin.ext hj]

variable (hn : ∀ u, 1 + p * q ≤ n u)

include hn in
lemma otherHeight_lt (u : Fin p) (x : Fin (n u)) : otherHeight q u x < n (otherPile q u x) := by
  rcases height_cases p (q := q) x with ⟨v, t, ht, e⟩ | h
  · rw [e, (other_block u v ht).1, (other_block u v ht).2]
    have := block_lt u ht; have := hn v; omega
  · rw [(other_rest u h).1, (other_rest u h).2]; exact x.isLt

/-- Transpose the blocks. -/
noncomputable def turn (x : Fin N) : Fin N :=
  posn hs (otherPile q ((places hs).symm x).1 ((places hs).symm x).2) ⟨_, otherHeight_lt hn _ ((places hs).symm x).2⟩

lemma turn_posn (u : Fin p) (j : Fin (n u)) : turn hs hn (posn hs u j) =
    posn hs (otherPile q u j) ⟨_, otherHeight_lt hn u j⟩ := by
  unfold turn
  have e := places_posn hs u j
  exact posn_congr hs (by rw [e]) (congrArg (fun s : Σ u, Fin (n u) => otherHeight q s.1 s.2) e)

lemma turn_turn : Involutive (turn hs hn) := fun x => by
  obtain ⟨u, j, rfl⟩ := exists_posn hs x
  rw [turn_posn, turn_posn]
  rcases height_cases p (q := q) j with ⟨v, t, ht, e⟩ | h
  · refine posn_congr hs ?_ ?_ <;> simp only [e, (other_block u v ht).1, (other_block u v ht).2]
    · exact (other_block v u ht).1
    · exact (other_block v u ht).2
  · refine posn_congr hs ?_ ?_ <;> simp only [(other_rest u h).1, (other_rest u h).2]

/-- The route. -/
noncomputable def transpose : Deck N := (turn_turn hs hn).toPerm

lemma transpose_apply (x : Fin N) : transpose hs hn x = turn hs hn x := rfl

lemma transpose_mul_self : transpose hs hn * transpose hs hn = 1 :=
  Equiv.ext fun x => turn_turn hs hn x

/-- It has an even table. -/
lemma room_transpose {r : Fin p → ℕ} (hr : ∀ u, n u = p * q + r u) (i j : Fin p) :
    room (fun x => (pileOf hs (transpose hs hn x), pileOf hs x)) (i, j) = evenTable q r i j := by
  have off : ∀ i ≠ j, room (fun x => (pileOf hs (transpose hs hn x), pileOf hs x)) (i, j) = q := by
    intro i ij
    have lt : ∀ t ∈ range q, 1 + (i * q + t) < n j := fun t ht => by
      have := block_lt i (mem_range.mp ht); have := hn j; omega
    refine (card_bij (fun t ht => posn hs j ⟨_, lt t ht⟩) (fun t ht => ?_) (fun t _ t' _ h => ?_) fun x hx => ?_).symm.trans (card_range q)
    · rw [mem_filter]
      beta_reduce
      rw [transpose_apply, turn_posn, pileOf_posn, pileOf_posn]
      exact ⟨mem_univ _, Prod.ext (other_block j i (mem_range.mp ht)).1 rfl⟩
    · have := congrArg Fin.val h
      simp only [posn] at this; omega
    · obtain ⟨v, x, rfl⟩ := exists_posn hs x
      rw [mem_filter] at hx
      beta_reduce at hx
      rw [transpose_apply, turn_posn, pileOf_posn, pileOf_posn, Prod.mk.injEq] at hx
      obtain ⟨-, h, rfl⟩ := hx
      rcases height_cases p (q := q) x with ⟨w, t, ht, e⟩ | c
      · rw [e, (other_block v w ht).1] at h
        subst h
        exact ⟨t, mem_range.mpr ht, posn_congr hs rfl e.symm⟩
      · rw [(other_rest v c).1] at h; exact absurd h.symm ij
  by_cases ij : i = j
  · subst ij
    have sum : ∑ v, room (fun x => (pileOf hs (transpose hs hn x), pileOf hs x)) (v, i) = n i := by
      rw [← room_pileOf hs i, room, card_eq_sum_card_fiberwise (f := fun x => pileOf hs (transpose hs hn x)) (t := univ)
        fun _ _ => mem_univ _]
      refine sum_congr rfl fun j _ => congrArg Finset.card ?_
      ext x; simp [Prod.ext_iff, and_comm]
    rw [← add_sum_erase _ _ (mem_univ i), sum_congr rfl fun v hv => off v (ne_of_mem_erase hv), sum_const,
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, smul_eq_mul, hr] at sum
    have : p * q = (p - 1) * q + q := by
      have := i.pos
      rw [← Nat.succ_mul]; congr 1; omega
    simp only [evenTable, ite_true]; omega
  · rw [off i ij, evenTable, ite_eq_right ij]

/-- A labelled pile is a head, blocks and a tail. -/
lemma laid_blocks {ι α : Type*} (who : ι → Option (Fin p)) (f : ℕ → α) (hn : ∀ u, 1 + p * q ≤ n u) :
    laid n who f = inSlots who (blocks (fun u => [f (prefixCap p n u)])
      (fun u => (List.range (n u - (1 + p * q))).map fun t => f (prefixCap p n u + (1 + p * q + t)))
      fun u v => (List.range q).map fun t => f (prefixCap p n u + (1 + (v * q + t)))) := by
  rw [laid_inSlots]
  congr 1; funext u
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hn u)
  have cells : ∀ (g : ℕ → α) (p : ℕ), (List.range (p * q)).map g =
      (List.range p).flatMap fun v => (List.range q).map fun t => g (v * q + t) := by
    intro g p
    induction p with
    | zero => simp
    | succ p ih => rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]; simp [Function.comp_def]
  have fin : ∀ g : ℕ → List α, (List.finRange p).flatMap (fun v : Fin p => g v) = (List.range p).flatMap g := fun g => by
    have : List.range p = (List.finRange p).map Fin.val := by apply List.ext_getElem <;> simp
    rw [this, List.flatMap_map]
  unfold blocks
  beta_reduce
  rw [hk, Nat.add_sub_cancel_left, List.range_add, List.map_append, List.range_add, List.map_append,
    fin fun v : ℕ => (List.range q).map fun t => f (prefixCap p n u + (1 + (v * q + t))), List.map_map,
    cells ((fun j => f (prefixCap p n u + j)) ∘ (1 + ·)) p]
  simp [Function.comp_def]

/-- Transposing the matrix of blocks is `transpose`. -/
lemma laid_transpose {ι : Type*} (who : ι → Option (Fin p)) : laid n who (card (transpose hs hn)) =
    inSlots who (blocks (fun u => [prefixCap p n u])
      (fun u => (List.range (n u - (1 + p * q))).map fun t => prefixCap p n u + (1 + p * q + t))
      fun u v => (List.range q).map fun t => prefixCap p n v + (1 + (u * q + t))) := by
  have at' : ∀ (u : Fin p) (x : ℕ) (hx : x < n u), card (transpose hs hn) (prefixCap p n u + x) =
      prefixCap p n (otherPile q u x) + otherHeight q u x := by
    intro u x hx
    have lt : prefixCap p n u + x < N := pos_lt hs u ⟨x, hx⟩
    rw [card, dite_eq_left lt]
    exact congrArg Fin.val (turn_posn hs hn u ⟨x, hx⟩)
  rw [laid_blocks who _ hn]
  congr 1; funext u
  have big := hn u
  have hd : card (transpose hs hn) (prefixCap p n u) = prefixCap p n u := by
    have := at' u 0 (by omega)
    rwa [(other_rest u (by omega)).1, (other_rest u (by omega)).2] at this
  unfold blocks
  beta_reduce
  rw [hd]
  congr 1
  · congr 2; funext v
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    have := block_lt v ht
    rw [at' u _ (by omega), (other_block u v ht).1, (other_block u v ht).2]
  · refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    rw [at' u _ (by omega), (other_rest u (by omega)).1, (other_rest u (by omega)).2]

end Places

/-! ### The plan -/

/-- Phase errors add to the distance of the ideal chain. -/
theorem Deals.tv_le_sum {ι : Type*} [DecidableEq ι] [Fintype ι] {n : Fin p → ℕ} (hs : ∑ i, n i = N) {who : ι → Option (Fin p)}
    {slot : Fin p → ι} {a b : ι} {start route finish : Script ι} {K : Deck N} {cap : ℕ}
    (D : Deals N n who slot a b start route finish K) (hn : ∀ u, 0 < n u) {f : ℕ → ℚ} (mix : Mixes hs K f) {r : Fin p → ℕ}
    {rs : List (Fin p → ℕ)} (h : (start ++ deals slot route finish r rs).Plays cap N a b) :
    (start ++ deals slot route finish r rs).tv N a b ≤ (f rs.length + ((r :: rs).map (sweepTV n)).sum : ℚ) := by
  refine h.tv_le fun E _ => ?_
  have g1 := (within_event E).comp fun τ : Deck N => τ * K⁻¹
  have near := plan_sub_le (P := ideal hs) (κ := shift K) (A := phases hs) (e := sweepTV n) (phases_near hs hn) g1 (r :: rs) 1
  have far := mix rs.length _ 1 g1 1
  rw [List.length_cons] at near
  rw [avg_shift K⁻¹ fun σ : Deck N => if E (deck σ) then (1 : ℝ) else 0, avg_event] at far
  rw [Script.expect_append, Script.expect_still D.still.1, D.start_eq,
    laid_congr (g := card (1 : Deck N)) hs (fun i h => by simp [card, h]), D.eq_plan hs]
  simp only [onePile_same] at near far ⊢
  unfold phases at near
  rw [Rat.cast_add]
  linarith [(abs_le.mp near).1, (abs_le.mp far).1]

/-- Pile `x < p` in slot `x`, four empty slots behind. -/
def firstSlots (p : ℕ) (x : Fin (p + 3 + 1)) : Option (Fin p) := if h : (x : ℕ) < p then some ⟨x, h⟩ else none

lemma holds_first (p : ℕ) : Holds (firstSlots p) fun u : Fin p => Fin.ofNat (p + 3 + 1) u := by
  intro x u
  have v : ((Fin.ofNat (p + 3 + 1) (u : ℕ) : Fin (p + 3 + 1)) : ℕ) = u := Nat.mod_eq_of_lt (by omega)
  unfold firstSlots
  split_ifs with h
  · rw [Option.some.injEq, Fin.ext_iff, Fin.ext_iff, v]
  · refine ⟨fun c => (by cases c), fun c => absurd ?_ h⟩
    rw [c, v]; exact u.isLt

/-- All pairs of piles. -/
noncomputable def allPairs (p : ℕ) : List (Fin p × Fin p) := (univ.filter fun x : Fin p × Fin p => x.1 < x.2).toList

lemma allPairs_length (p : ℕ) : 2 * (allPairs p).length = p * (p - 1) := by
  have e : #(univ.filter fun x : Fin p × Fin p => x.2 < x.1) = #(univ.filter fun x : Fin p × Fin p => x.1 < x.2) :=
    card_equiv (Equiv.prodComm _ _) fun x => by simp
  have all : #(univ.filter fun x : Fin p × Fin p => x.1 < x.2) + #(univ.filter fun x : Fin p × Fin p => x.2 < x.1) =
      #(univ : Finset (Fin p)).offDiag := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun x _ h => not_lt.mpr (le_of_lt h))]
    congr 1; ext x; simp [lt_or_lt_iff_ne]
  rw [offDiag_card, card_univ, Fintype.card_fin, e] at all
  rw [allPairs, length_toList, Nat.mul_sub, mul_one]; omega

/-- Cuts of a plan with `R` routes, and stacks. -/
def handCuts (p R : ℕ) : ℕ := (p - 1) * (1 + 2 * p * R)

/-- **The plan**: `p` piles of `m u = p q + r u` cards, `R` routes, `b` riffles of each pile before, between and after them. -/
theorem transpose_reaches {m : ℕ → ℕ} {r : Fin p → ℕ} {cap : ℕ} (p2 : 2 ≤ p) (hs : before m p = N)
    (hm : ∀ u : Fin p, m u = p * q + r u) (r2 : ∀ u, 2 ≤ r u) (hr : ∀ u, r u ≤ 2 * p) (m0 : ∀ v, 0 < m v)
    (hcap : ∀ u : Fin p, m u ≤ cap) (hq : 8 * (p * p + 2) ^ 2 ≤ q) (R b : ℕ) {d : ℚ} (d0 : 0 ≤ d)
    (hd : ((spread p / q) ^ R * (4 * (p * q)) ^ (p * p) : ℚ) ≤ (2 * d) ^ 2) :
    ∃ M ≤ 2 * handCuts p (R + 1), Reaches cap N (d + (R + 2) * ∑ u : Fin p, rifflePassTV (m u) b)
      (p * (R + 2) * b, handCuts p (R + 1), handCuts p (R + 1), M) := by
  classical
  let n : Fin p → ℕ := fun u => m u
  have hs' : ∑ u, n u = N := by rw [← hs, before, ← Fin.sum_univ_eq_sum_range]
  have hn : ∀ u, 1 + p * q ≤ n u := fun u => by have := hm u; have := r2 u; simp only [n]; omega
  have q0 : 0 < q := by nlinarith
  let K := transpose hs' hn
  let who := firstSlots p
  let s : ℕ → Fin (p + 3 + 1) := Fin.ofNat (p + 3 + 1)
  let slot : Fin p → Fin (p + 3 + 1) := fun u => s u
  have hold : Holds who slot := holds_first p
  have val : ∀ e < p + 4, (s e : ℕ) = e := fun e he => Nat.mod_eq_of_lt he
  let L := allPairs p
  let route := pairsScript slot (s p) (s (p + 1)) (s (p + 2)) (s (p + 3)) q L
  -- the pieces
  have hroute : Moves cap route (laid n who id) (laid n who (card K)) (4 * L.length) (4 * L.length) := by
    rw [laid_transpose hs' hn who, laid_blocks who id hn]
    have := transpose_moves (cap := cap) hold (x := s p) (y := s (p + 1)) (z := s (p + 2)) (w := s (p + 3)) (q := q)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have : ¬(e : ℕ) < p := by
          rcases he with rfl | rfl | rfl | rfl <;> rw [val _ (by omega)] <;> omega
        exact dite_eq_right this)
      (by simp [Fin.ext_iff, val]) q0 (h := fun u => [prefixCap p n u])
      (t := fun u => (List.range (n u - (1 + p * q))).map fun t => prefixCap p n u + (1 + p * q + t)) (fun _ => rfl)
      (fun u c => by
        have := congrArg List.length c
        have := hm u; have := r2 u
        simp [n] at *; omega) L
      (fun x hx => (mem_filter.mp (mem_toList.mp hx)).2) (nodup_toList _)
      (M := fun u v => (List.range q).map fun t => prefixCap p n u + (1 + (v * q + t))) fun u v => by simp
    have mem : ∀ a b : Fin p, (a, b) ∈ L ↔ a < b := fun a b => by simp [L, allPairs]
    have turned : ∀ M : Fin p → Fin p → List ℕ, (fun a b => if (a, b) ∈ L ∨ (b, a) ∈ L then M b a else M a b) = fun a b => M b a := by
      intro M; funext a b
      simp only [mem]
      split_ifs with h
      · rfl
      · push Not at h; rw [le_antisymm h.2 h.1]
    rw [turned] at this
    exact this
  obtain ⟨hgather, hdeal⟩ := gather_moves (cap := cap) (who := who) hold m0 (show p - 1 < p by omega)
  have g0 : gathered who m 0 = laid n who id := gathered_none m
  have g1 : gathered who m (p - 1) = newDeck N (s 0) := by rw [gathered_all hold (by omega) m, hs]
  rw [g0, g1] at hgather hdeal
  have D : Deals N n who slot (s 0) (s 0) (dealOut s m (p - 1)) route (gather s (p - 1)) K :=
    ⟨hold, ⟨hdeal.still, hroute.still, hgather.still⟩, hdeal.move, hroute.move, hgather.move⟩
  -- its counts
  have full : ∀ (f : ℕ → ℕ) u, len (laid n who f) (slot u) = n u := fun f u => by
    rw [laid_inSlots, len, inSlots_slot hold]; simp
  have same : len (laid n who (card K)) = len (laid n who id) := by
    funext x; simp only [len, laid_inSlots, inSlots]; cases who x <;> simp
  obtain ⟨m1, h1, run1⟩ := hdeal.run
  obtain ⟨m2, h2, run2⟩ := hroute.run
  obtain ⟨m3, h3, run3⟩ := hgather.run
  rw [same] at run2
  have run := run1.append (deals_run (fun u => by rw [full]; exact ⟨by have := hm u; have := r2 u; simp only [n]; omega, hcap u⟩)
    run2 run3 (fun _ => b) (List.replicate (R + 1) fun _ => b))
  have lone : len (newDeck N (s 0)) = onlySize (s 0) N := by
    funext x; simp only [len, onePile, onlySize, update_apply]; split_ifs <;> simp
  rw [lone] at run
  obtain ⟨plays, sum⟩ := run.plays Script.tally_lens (b := s 0) fun i hi => by simp [onlySize, hi]
  have s0 : s 0 = 0 := rfl
  have mixes : Mixes hs' K fun k => if k = R + 1 then d else 1 := by
    refine mixes_of_round (u := pileOf hs') hs' (pileOf_posn hs') (transpose_mul_self hs' hn) fun k => ?_
    by_cases hk : k = R + 1
    swap
    · left; simp [hk]
    right
    subst hk
    refine ⟨by omega, ?_⟩
    rw [ite_eq_left rfl]
    have pw := even_powers p2 hq hr (transpose_mul_self hs' hn) (fun u => (room_pileOf hs' u).trans (hm u))
      (room_transpose hs' hn hm) R
    have hd := (Rat.cast_le (K := ℝ)).mpr hd
    push_cast at hd
    have d0 : (0 : ℝ) ≤ d := by exact_mod_cast d0
    have := Real.sqrt_le_iff.mpr ⟨by linarith, pw.trans hd⟩
    linarith
  have pairs := allPairs_length p
  refine ⟨m1 + ((R + 1) * m2 + m3), ?_, p + 3, _, plays, ?_, sum.trans ?_⟩
  · have e : handCuts p (R + 1) = (p - 1) + (R + 1) * (4 * L.length) := by
      rw [show 4 * L.length = 2 * (2 * L.length) by ring, pairs, handCuts]; ring
    have := Nat.mul_le_mul_left (R + 1) h2
    rw [e]; nlinarith
  · refine (D.tv_le_sum hs' (fun u => m0 u) mixes plays).trans (le_of_eq ?_)
    rw [List.length_replicate, ite_eq_left rfl, ← List.replicate_succ, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have : sweepTV n (fun _ => b) = ∑ u : Fin p, rifflePassTV (m u) b := (Fin.sum_univ_def _).symm
    rw [this]; push_cast; ring
  · have phase : ∀ S, phaseSum Action.tallyOf slot S (fun _ => b) = (p * b, 0, 0, 0) := fun S => by
      simp [phaseSum, Action.weigh]
    have e : handCuts p (R + 1) = (p - 1) + (R + 1) * (4 * L.length) := by
      rw [show 4 * L.length = 2 * (2 * L.length) by ring, pairs, handCuts]; ring
    rw [← List.replicate_succ, List.map_replicate, List.sum_replicate, phase, List.length_replicate, e]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-! ### Every large deck -/

/-- `N` cards in `p` piles, as even as possible. -/
lemma before_even (hp : 0 < p) (N : ℕ) : before (fun v => (N + v) / p) p = N := by
  induction N with
  | zero =>
    refine sum_eq_zero fun v hv => ?_
    rw [zero_add]; exact Nat.div_eq_of_lt (mem_range.mp hv)
  | succ N ih =>
    have a := sum_range_succ (fun v => (N + v) / p) p
    have b := sum_range_succ' (fun v => (N + v) / p) p
    have c : before (fun v => (N + 1 + v) / p) p = ∑ v ∈ range p, (N + (v + 1)) / p :=
      sum_congr rfl fun v _ => by beta_reduce; rw [add_assoc, add_comm 1 v]
    rw [Nat.add_div_right _ hp] at a
    rw [c]
    simp only [before, add_zero] at ih a b
    omega

/-- Blocks of this many cards are enough for `ε = 2 ^ -k`. -/
def enough (p k : ℕ) : ℕ := 8 * (p * p + 2) ^ 2 + 4 ^ k * (spread p ^ (p * p + 1) * (4 * p) ^ (p * p))

/-- **Any number `p` of hands.**  For `ε = 2 ^ -k` and every large enough deck of at most `p cap` cards, `p² + 2` routes are enough:
with `L = ⌊log₂ (N - 1)⌋`, `p (p² + 3) (2 L + k + p + 4)` riffles, and a number of cuts and stacks that depends on `p` alone. -/
theorem many_hands {cap L : ℕ} (p2 : 2 ≤ p) (hcap : N ≤ p * cap) (k : ℕ) (hN : enough p k * (p * p) + 2 * p ≤ N)
    (hL : L = Nat.log 2 (N - 1)) : ∃ M ≤ 2 * handCuts p (p * p + 2), Reaches cap N (1 / 2 ^ k)
      (p * (p * p + 3) * (2 * L + k + p + 4), handCuts p (p * p + 2), handCuts p (p * p + 2), M) := by
  have p0 : 0 < p := by omega
  have pp : 0 < p * p := Nat.mul_pos p0 p0
  -- sizes
  set q := (N - 2 * p) / (p * p) with hq
  set s := (N - 2 * p) % (p * p) with hs
  have large : enough p k ≤ q := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have sl : s < p * p := Nat.mod_lt _ pp
  have split : N = p * (p * q + 2) + s := by
    have := Nat.div_add_mod (N - 2 * p) (p * p)
    rw [← hq, ← hs] at this
    calc N = (p * p * q + s) + 2 * p := by omega
      _ = _ := by ring
  have size : ∀ v, (N + v) / p = p * q + 2 + (s + v) / p := fun v => by
    rw [split, add_assoc, Nat.mul_add_div p0]
  have some : ∀ v, 0 < (N + v) / p := fun v => by rw [size]; positivity
  have rest : ∀ u : Fin p, (s + u) / p ≤ p := fun u => by
    refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
    have := u.isLt
    rw [Nat.mul_succ]; omega
  have q1 : 8 * (p * p + 2) ^ 2 ≤ q := (Nat.le_add_right _ _).trans large
  have q2 : 4 ^ k * (spread p ^ (p * p + 1) * (4 * p) ^ (p * p)) ≤ q := (Nat.le_add_left _ _).trans large
  have q0 : 0 < q := by nlinarith
  have qQ : (0 : ℚ) < q := by exact_mod_cast q0
  have two : (0 : ℚ) < 2 ^ k := by positivity
  obtain ⟨M, hM, h⟩ := transpose_reaches (N := N) (q := q) (m := fun v => (N + v) / p) (r := fun u => 2 + (s + u) / p) (cap := cap) p2
    (before_even p0 N) (fun u => by rw [size, add_assoc]) (fun u => Nat.le_add_right _ _) (fun u => by have := rest u; omega)
    some
    (fun u => Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by have := u.isLt; rw [Nat.mul_succ]; omega)))
    q1 (p * p + 1) (2 * L + k + p + 4) (d := 1 / 2 ^ (k + 1)) (by positivity) (by
      have q2 : (4 ^ k * (spread p ^ (p * p + 1) * (4 * p) ^ (p * p)) : ℚ) ≤ q := by exact_mod_cast q2
      have e : (2 * (1 / 2 ^ (k + 1)) : ℚ) ^ 2 = 1 / 4 ^ k := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul, pow_succ]; field_simp; ring
      have e' : ((spread p / q) ^ (p * p + 1) * (4 * (p * q)) ^ (p * p) : ℚ) =
          spread p ^ (p * p + 1) * (4 * p) ^ (p * p) / q := by
        rw [div_pow, ← mul_assoc 4, mul_pow _ (q : ℚ), pow_succ (q : ℚ)]; field_simp
      rw [e, e', div_le_div_iff₀ qQ (by positivity)]
      linarith)
  refine ⟨M, hM, ?_⟩
  obtain ⟨t, as, h1, h2, h3⟩ := h
  refine ⟨t, as, h1, h2.trans (Rat.cast_le.mpr ?_), h3.trans (by rw [show p * (p * p + 1 + 2) = p * (p * p + 3) by ring])⟩
  -- phase errors
  have up : N ≤ 2 ^ (L + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N - 1)
    rw [← hL] at this; omega
  have up : (N : ℚ) ≤ 2 ^ (L + 1) := by exact_mod_cast up
  have sum : (∑ u : Fin p, (((N + u) / p : ℕ) : ℚ)) = N := by
    have := before_even p0 N
    rw [before, ← Fin.sum_univ_eq_sum_range] at this
    exact_mod_cast this
  have phases : ∑ u : Fin p, rifflePassTV ((N + u) / p) (2 * L + k + p + 4) ≤ (N * N / 2 ^ (2 * L + k + p + 4 + 1) : ℚ) := by
    calc _ ≤ ∑ u : Fin p, (((N + u) / p : ℕ) : ℚ) * N / 2 ^ (2 * L + k + p + 4 + 1) := by
          refine sum_le_sum fun u _ => (rifflePassTV_le (some u) _).trans ?_
          have : (((N + u) / p : ℕ) : ℚ) ≤ N := by
            rw [← sum]
            exact single_le_sum (f := fun u : Fin p => (((N + u) / p : ℕ) : ℚ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ u)
          gcongr
          linarith
      _ = _ := by rw [← sum_div, ← sum_mul, sum]
  have few : ((p * p + 3 : ℕ) : ℚ) ≤ 2 ^ (p + 2) := by
    have : ∀ p, 2 ≤ p → p * p + 3 ≤ 2 ^ (p + 2) := fun p h => by
      induction p, h using Nat.le_induction with
      | base => norm_num
      | succ p h ih => rw [show p + 1 + 2 = p + 2 + 1 by ring, pow_succ]; nlinarith
    exact_mod_cast this p p2
  have N0 : (0 : ℚ) ≤ N := Nat.cast_nonneg N
  calc _ ≤ 1 / 2 ^ (k + 1) + (2 ^ (p + 2) * (2 ^ (L + 1) * 2 ^ (L + 1) / 2 ^ (2 * L + k + p + 4 + 1)) : ℚ) := by
        push_cast at few phases ⊢
        have : (p * p + 1 + 2 : ℚ) ≤ 2 ^ (p + 2) := by linarith
        refine add_le_add_right (mul_le_mul this (phases.trans ?_) ?_ (by positivity)) _
        · gcongr
        · exact sum_nonneg fun u _ => pass_nonneg (some u) _
    _ = 1 / 2 ^ k := by
        rw [show 2 * L + k + p + 4 + 1 = (p + 2) + (L + 1) + (L + 1) + (k + 1) by ring]
        simp only [pow_add]; field_simp; norm_num

/-- **Any fixed number of hands, both directions.**  For `p ≥ 2`, `ε = 2 ^ -k`, every large enough deck of `N ≤ p cap` cards and constant
prices at which a cut and a stack cost at least `(L + 1) / (cap - 1)` riffles: a script with `p (p² + 3) (2 L + k + p + 4)` riffles and
a number of cuts, stacks and carries that depends on `p` alone does it, and nothing takes less time than `(N - 1) / (cap - 1)` times
`L - 1/2 - ε (L² + 3 L + 8) / 2` riffles. -/
theorem many_hands_between {cap L : ℕ} (p2 : 2 ≤ p) (hcap : N ≤ p * cap) (k : ℕ) (hN : enough p k * (p * p) + 2 * p ≤ N)
    (hL : L = Nat.log 2 (N - 1)) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * (L + 1) ≤ (x + y) * (cap - 1)) :
    (∃ (t : ℕ) (as : Script (Fin (t + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ ((1 / 2 ^ k : ℚ) : ℝ) ∧
      as.time (constant ρ x y c) N 0 ≤ ρ * (p * (p * p + 3) * (2 * L + k + p + 4)) + handCuts p (p * p + 2) * (x + y + 2 * c)) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap N r r' →
      as.tv N r r' ≤ 1 / 2 ^ k →
        (ρ : ℝ) * ((N - 1) * (L - 1 / 2 - 1 / 2 ^ k * (L ^ 2 + 3 * L + 8) / 2)) ≤
          (cap - 1) * as.time (constant ρ x y c) N r := by
  have N4 : 4 ≤ N := by omega
  have cap0 : 1 ≤ cap := Nat.pos_of_ne_zero fun h => by rw [h] at hcap; omega
  refine ⟨?_, fun ι _ _ as r r' h tv => h.time_ge_passes (by omega) cap0 (by positivity) tv hρ hc hL dear⟩
  obtain ⟨M, hM, h⟩ := many_hands p2 hcap k hN hL
  obtain ⟨t, as, h1, h2, h3⟩ := h.time
  have hM : (M : ℚ) ≤ 2 * handCuts p (p * p + 2) := by exact_mod_cast hM
  refine ⟨t, as, h1, h2, ?_⟩
  rw [h3]; push_cast
  nlinarith [mul_le_mul_of_nonneg_left hM hc]

end Shufflemath.HumanTime
