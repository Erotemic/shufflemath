module

public import Shufflemath.HumanTime.Halves
public import Shufflemath.HumanTime.OneHand
public import Shufflemath.HumanTime.Sizes

@[expose] public section

/-!
# Two hands, every deck, both directions

A deck of `N` cards in two piles of `⌊N / 2⌋` and `⌈N / 2⌉ ≤ cap`: riffle both piles, exchange `⌊N / 4⌋` cards, and
repeat.  `two_hands_reaches` prices any number of exchanges.  Since the exchange chain mixes at a rate that improves with
`N` (`halves_powers`), two exchanges are enough for `ε = 2 ^ -k` once `N ≥ 4 ^ (k + 3)` (`two_hands`): about `12 log₂ N`
riffles of half the deck, five cuts and five stacks, however large the deck.
-/

namespace Shufflemath.HumanTime

open Finset Function FiniteDeck

/-- `r` riffles leave a pile of `n` cards within `n (n - 1) / 2 ^ (r + 1)` of uniform. -/
lemma rifflePassTV_le {n : ℕ} (hn : 0 < n) (r : ℕ) : rifflePassTV n r ≤ n * (n - 1) / 2 ^ (r + 1) := by
  rw [rifflePassTV_eq_tv n hn]
  set P := powConv (singleRiffleLaw n) r
  set η : ℝ := n * (n - 1) / 2 ^ (r + 1) with hη
  have f0 : (0 : ℝ) < n.factorial := by positivity
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have η0 : 0 ≤ η := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have unif : ∀ q, (Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) q : ℝ) = 1 / n.factorial := fun q => by
    rw [GSR.mass_uniformDist]; simp [Fintype.card_perm]
  have one : ∑ q, (Dist.mass P q : ℝ) = 1 := by exact_mod_cast P.sum_mass
  have each : ∀ q, |(Dist.mass P q : ℝ) - Dist.mass (GSR.uniformDist (Equiv.Perm (Fin n))) q| ≤
      Dist.mass P q - 1 / n.factorial + 2 * η / n.factorial := fun q => by
    have := mass_passes_ge hn r q
    rw [← hη, sub_div] at this
    have p : 0 ≤ η / n.factorial := by positivity
    rw [unif, abs_le, mul_div_assoc]
    constructor <;> linarith
  have total := sum_le_sum fun q (_ : q ∈ univ) => each q
  rw [sum_add_distrib, sum_sub_distrib, one, sum_const, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one_div_cancel f0.ne', mul_div_cancel₀ _ f0.ne'] at total
  have : ((Dist.tv P (GSR.uniformDist (Equiv.Perm (Fin n))) : ℚ) : ℝ) ≤ η := by
    simp only [Dist.tv, vectorTV]
    push_cast
    linarith
  rw [hη] at this
  exact_mod_cast this

/-! ### The exchange as a round -/

variable {N : ℕ}

/-- The pile of a place. -/
def side (N : ℕ) (x : Fin N) : Fin 2 := if (x : ℕ) < N / 2 then 0 else 1

lemma room_places {C : Type*} [DecidableEq C] {v : Fin N → C} {i : C} (a : ℕ) {b : ℕ} (hb : b ≤ N)
    (h : ∀ x : Fin N, v x = i ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < b) : room v i = b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun x _ => x) (fun x hx => by simpa [h] using hx) (fun x _ y _ h => Fin.ext h) fun x hx => ?_
  have hx := mem_Ico.mp hx
  exact ⟨⟨x, by omega⟩, by simpa [h] using hx, rfl⟩

/-- The exchange of a quarter of the deck. -/
noncomputable abbrev swapHalves (N : ℕ) : Deck N :=
  twoPileSwap N (N / 2) (N / 4) (by omega) (by omega) (by omega)

lemma room_exchange (i j : Fin 2) : room (fun x => (side N (swapHalves N x), side N x)) (i, j) =
    table₂ (N / 4) (N / 2 - 2 * (N / 4)) (N - N / 2 - 2 * (N / 4)) i j := by
  have v := swap_val (N := N) (m := N / 2) (k := N / 4) (by omega) (by omega) (by omega)
  fin_cases i <;> fin_cases j
  · refine (room_places 0 (b := N / 2 - N / 4) (by omega) fun x => ?_).trans (by simp [table₂]; omega)
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (N / 2) (b := N / 2 + N / 4) (by omega) fun x => ?_).trans (by simp [table₂])
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (N / 2 - N / 4) (b := N / 2) (by omega) fun x => ?_).trans (by simp [table₂]; omega)
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine (room_places (N / 2 + N / 4) (b := N) le_rfl fun x => ?_).trans (by simp [table₂]; omega)
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega

/-- `R + 2` exchanges bring the ideal chain within `d` of uniform. -/
lemma halves_mixes (hN : 64 ≤ N) (hs : ∑ i, caps N (N / 2) i = N) {R : ℕ} {d : ℚ} (d0 : 0 ≤ d)
    (hd : (256 : ℚ) ^ (R + 1) * (9 * N) ≤ (2 * d) ^ 4 * (N ^ 3) ^ (R + 1)) :
    Mixes hs (swapHalves N) fun k => if k = R + 2 then d else 1 := by
  have inv : swapHalves N * swapHalves N = 1 := swap_mul_self (by omega) (by omega) (by omega)
  refine mixes_of_round (u := side N) hs (fun i j => ?_) inv fun k => ?_
  · have : (posn hs i j : ℕ) = prefixCap 2 (caps N (N / 2)) i + j := rfl
    have lt := j.isLt
    fin_cases i
    · have p : prefixCap 2 (caps N (N / 2)) 0 = 0 := by simp [prefixCap]
      have lt : (j : ℕ) < N / 2 := lt
      simp only [side]; simp_all
    · have p : prefixCap 2 (caps N (N / 2)) 1 = N / 2 := by simp [prefixCap]
      simp only [side]; simp_all
  by_cases hk : k = R + 2
  swap
  · left; simp [hk]
  right
  subst hk
  refine ⟨by omega, ?_⟩
  rw [ite_eq_left rfl]
  have r0 : room (side N) 0 = 2 * (N / 4) + (N / 2 - 2 * (N / 4)) :=
    (room_places 0 (b := N / 2) (by omega) fun x => by simp [side]).trans (by omega)
  have r1 : room (side N) 1 = 2 * (N / 4) + (N - N / 2 - 2 * (N / 4)) :=
    (room_places (N / 2) (b := N) le_rfl fun x => by simp [side]).trans (by omega)
  have pw := halves_powers (by omega) (by omega) (by omega) (by omega) (by omega) inv r0 r1 room_exchange R
  have n64 : (64 : ℝ) ≤ N := by exact_mod_cast hN
  have ss : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by linarith)
  have hd := (Rat.cast_le (K := ℝ)).mpr hd
  push_cast at hd
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast d0
  have key : (16 * Real.sqrt N / (N : ℝ) ^ 2) ^ (R + 1) * (3 * Real.sqrt N) ≤ (2 * d) ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have e : ((16 * Real.sqrt N / (N : ℝ) ^ 2) ^ (R + 1) * (3 * Real.sqrt N)) ^ 2 =
        256 ^ (R + 1) * (9 * N) / ((N : ℝ) ^ 3) ^ (R + 1) := by
      rw [mul_pow, mul_pow 3, ss, ← pow_mul, mul_comm (R + 1) 2, pow_mul, div_pow, mul_pow, ss]
      have : (16 : ℝ) ^ 2 * N / ((N : ℝ) ^ 2) ^ 2 = 256 / (N : ℝ) ^ 3 := by
        have : (N : ℝ) ≠ 0 := by linarith
        field_simp; norm_num
      rw [this, div_pow]; ring
    rw [e, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hd
      _ = _ := by ring
  have := Real.sqrt_le_iff.mpr ⟨by linarith, pw.trans key⟩
  linarith

/-! ### The plan -/

variable {m k cap : ℕ}

/-- Phase errors add to the distance of the ideal chain. -/
theorem twoPiles_tv_le' {r : ℕ × ℕ} {rs : List (ℕ × ℕ)} (hm : m < N) (h0m : 0 < m) (hk0 : k ≤ m) (hk1 : k ≤ N - m)
    {hs : ∑ i, caps N m i = N} {f : ℕ → ℚ} (mix : Mixes hs (twoPileSwap N m k hm.le hk0 hk1) f)
    (h : (twoPiles m k r rs).Plays cap N 0 0) :
    (twoPiles m k r rs).tv N 0 0 ≤ (f rs.length + ((r :: rs).map (phaseTV N m)).sum : ℚ) := by
  refine h.tv_le fun E _ => ?_
  let κ : Deck N → Deck N := fixedCutDeck hm.le hk0 hk1
  let g : Deck N → ℝ := fun τ => if E (deck (κ τ)) then (1 : ℝ) else 0
  have g1 : Within 1 g := (within_event E).comp κ
  have near := plan_sub_le (P := pileIdealProtocol N 2 (caps N m) hs) (κ := κ) (A := phaseKernel hs) (e := phaseTV N m)
    (h := g) (phase_near hm h0m hs) g1 (r :: rs) 1
  have same : idealStep (pileIdealProtocol N 2 (caps N m) hs) κ = idealStep (ideal hs) (shift (twoPileSwap N m k hm.le hk0 hk1)) := by
    funext G σ
    simp only [idealStep, ex_protocol]
    change _ = ex (sweep _ [0, 1] σ) _
    simp only [sweep, ex_comp, FiniteKernel.comp_id_right]
    rfl
  have far := mix rs.length g 1 g1 1
  rw [← same] at far
  rw [List.length_cons] at near
  have mean : avg g = (univ.filter fun σ : Deck N => E (deck σ)).card / N.factorial :=
    (avg_cut hm.le hk0 hk1 fun σ => if E (deck σ) then (1 : ℝ) else 0).trans (avg_event E)
  rw [mean] at far
  change _ ≤ Script.expect _ _ (doCut 0 2 m (newDeck N 0))
  rw [do_split (by decide) hm.le, rounds_eq hm.le hk0 hk1 hs r rs (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  simp only [onePile_same]
  change _ ≤ plan κ (phaseKernel hs) g (r :: rs) 1
  rw [Rat.cast_add]
  linarith [(abs_le.mp near).1, (abs_le.mp far).1]

lemma apart_four {i j : Fin 4} {s : Fin 4 → ℕ} : Apart i j s ↔
    (i < 0 ∧ 0 < j ∨ j < 0 ∧ 0 < i) ∧ s 0 ≠ 0 ∨ (i < 1 ∧ 1 < j ∨ j < 1 ∧ 1 < i) ∧ s 1 ≠ 0 ∨
      (i < 2 ∧ 2 < j ∨ j < 2 ∧ 2 < i) ∧ s 2 ≠ 0 ∨ (i < 3 ∧ 3 < j ∨ j < 3 ∧ 3 < i) ∧ s 3 ≠ 0 := by
  constructor
  · rintro ⟨x, hx⟩; fin_cases x
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr hx))
  · rintro (h | h | h | h) <;> exact ⟨_, h⟩

/-- Two piles, in slots 0 and `b`. -/
def two (b : Fin 4) (x y : ℕ) : Fin 4 → ℕ := update (onlySize 0 x) b y

/-- What the plan costs: in every second exchange both packets pass another pile, in the others one. -/
lemma rounds_runs {l q : ℕ} (hq : 0 < q) (hm : q < m) (hl : q < l) (hm' : m ≤ cap) (hl' : l ≤ cap) (r n : ℕ) (b c : Fin 4) (hbc : b = 2 ∧ c = 1 ∨ b = 1 ∧ c = 2) :
    Script.Runs cap Action.tallyOf (rounds m q (r, r) (List.replicate n (r, r)) 0 b c 3) (two b m l)
      (onlySize 0 (m + l)) (2 * (n + 1) * r, 2 * n, 2 * n + 1, if b = 2 then n + n / 2 else n + (n + 1) / 2) := by
  have ph : ∀ b : Fin 4, b ≠ 0 → Script.Runs cap Action.tallyOf (phase 0 b (r, r)) (two b m l)
      (two b m l) (r + r, 0, 0, 0) := fun b hb => by
    have p : ∀ i : Fin 4, i = 0 ∨ i = b → Script.Runs cap Action.tallyOf (List.replicate r (.riffle i)) (two b m l)
        (two b m l) (r, 0, 0, 0) := fun i hi => by
      have v : 2 ≤ two b m l i ∧ two b m l i ≤ cap := by
        rcases hi with rfl | rfl <;> simp [two, onlySize, hb.symm] <;> omega
      have := Script.Runs.passes (f := Action.tallyOf) (cap := cap) (i := i) (s := two b m l)
        v.1 v.2 r
      simpa [Action.weigh] using this
    exact (p 0 (.inl rfl)).append (p b (.inr rfl))
  induction n generalizing b c with
  | zero =>
    have b0 : b ≠ 0 := by rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have e : Script.Runs cap Action.tallyOf [.stack 0 b] (two b m l) (onlySize 0 (m + l)) (0, 0, 1, 0) := by
      refine ⟨⟨⟨b0.symm, ?_, ?_⟩, trivial⟩, ?_, ?_⟩
      · simp [two, onlySize, b0.symm]; omega
      · simp [two]; omega
      · funext x
        rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_cases x <;>
          simp [Script.after, Action.after, two, onlySize] <;> omega
      · rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          simp [Script.sumOf, Action.weigh, apart_four, two, onlySize]
    have := (ph b b0).append e
    refine ⟨this.ok, this.after, this.sum.trans ?_⟩
    simp; ring
  | succ n ih =>
    have b0 : b ≠ 0 := by rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have ex : Script.Runs cap Action.tallyOf (exchange 0 b c 3 m q) (two b m l) (two c m l)
        (0, 2, 2, if b = 2 then 1 else 2) := by
      have e : m - (m - q) = q := by omega
      have e' : l - q ≠ 0 := by omega
      have e'' : l ≠ 0 := by omega
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩
      · simp [exchange, Script.Ok, Action.Ok, Action.after, two, onlySize]; omega
      · funext x; fin_cases x <;> simp [exchange, Script.after, Action.after, two, onlySize] <;> omega
      · simp [exchange, Script.sumOf, Action.weigh, Action.after, apart_four, two, onlySize, e, e', e'', hq.ne']
      · simp [exchange, Script.Ok, Action.Ok, Action.after, two, onlySize]; omega
      · funext x; fin_cases x <;> simp [exchange, Script.after, Action.after, two, onlySize] <;> omega
      · simp [exchange, Script.sumOf, Action.weigh, Action.after, apart_four, two, onlySize, e, e', e'', hq.ne']
    have := (ph b b0).append (ex.append (ih c b (by tauto)))
    rw [List.replicate_succ]
    refine ⟨this.ok, this.after, this.sum.trans ?_⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- **Two hands.**  `R + 2` exchanges, with `r` riffles of both piles before, between and after them. -/
theorem two_hands_reaches (hN : 64 ≤ N) (hcap : N ≤ 2 * cap) {R r : ℕ} {d ε : ℚ} (d0 : 0 ≤ d)
    (hd : (256 : ℚ) ^ (R + 1) * (9 * N) ≤ (2 * d) ^ 4 * (N ^ 3) ^ (R + 1))
    (hε : d + (R + 3) * (N ^ 2 / 2 ^ (r + 2)) ≤ ε) :
    Reaches cap N ε (2 * (R + 3) * r, 2 * R + 5, 2 * R + 5, R + 2 + (R + 2) / 2) := by
  have start : Script.Runs cap Action.tallyOf [.cut 0 2 (N / 2)] (onlySize (0 : Fin 4) N) (two 2 (N / 2) (N - N / 2))
      (0, 1, 0, 0) := by
    refine ⟨⟨⟨by decide, by simp [onlySize], by omega, by simp [onlySize]; omega⟩, trivial⟩, ?_, ?_⟩
    · funext x; fin_cases x <;> simp [Script.after, Action.after, two, onlySize]; omega
    · simp [Script.sumOf, Action.weigh, apart_four, onlySize]
  have run := start.append (rounds_runs (cap := cap) (m := N / 2) (l := N - N / 2) (q := N / 4) (by omega) (by omega)
    (by omega) (by omega) (by omega) r (R + 2) 2 1 (.inl ⟨rfl, rfl⟩))
  obtain ⟨plays, sum⟩ := run.plays Script.tally_lens (b := 0) fun i hi => by simp [onlySize, hi]
  refine ⟨3, _, plays, ?_, sum.trans ?_⟩
  · have hs : ∑ i, caps N (N / 2) i = N := twoPilePartition_sum _ _ (by omega)
    refine (twoPiles_tv_le' (by omega) (by omega) (by omega) (by omega) (halves_mixes hN hs d0 hd) plays).trans
      (Rat.cast_le.mpr (le_trans ?_ hε))
    rw [List.length_replicate, ite_eq_left rfl]
    have one : phaseTV N (N / 2) (r, r) ≤ N ^ 2 / 2 ^ (r + 2) := by
      have each : ∀ n : ℕ, 0 < n → 2 * n ≤ N + 1 → rifflePassTV n r ≤ N ^ 2 / 2 ^ (r + 2) / 2 := fun n hn le => by
        refine (rifflePassTV_le hn r).trans ?_
        have le : (2 * n : ℚ) ≤ N + 1 := by exact_mod_cast le
        have hn : (1 : ℚ) ≤ n := by exact_mod_cast hn
        rw [div_div, show (2 : ℚ) ^ (r + 2) * 2 = 2 ^ (r + 1) * 4 by ring, ← div_div, div_right_comm]
        gcongr
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have := each (N / 2) (by omega) (by omega)
      have := each (N - N / 2) (by omega) (by omega)
      rw [phaseTV]; linarith
    rw [← List.replicate_succ, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℚ) (R + 2 + 1))
    push_cast at this ⊢
    linarith
  · simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by simp⟩

/-- **Two exchanges are enough**, for `ε = 2 ^ -k` and every deck of `N ≥ 4 ^ (k + 3)` cards that fits in two
hands: with `L = ⌊log₂ (N - 1)⌋`, `6 (2 L + k + 3)` riffles, five cuts, five stacks and three carried packets. -/
theorem two_hands {L : ℕ} (hcap : N ≤ 2 * cap) (k : ℕ) (hN : 4 ^ (k + 3) ≤ N) (hL : L = Nat.log 2 (N - 1)) :
    Reaches cap N (1 / 2 ^ k) (6 * (2 * L + k + 3), 5, 5, 3) := by
  have p4 : 0 < 4 ^ k := by positivity
  have h64 : 64 ≤ N := by rw [pow_add] at hN; omega
  have n0 : (0 : ℚ) < N := by exact_mod_cast (by omega : 0 < N)
  have := two_hands_reaches (cap := cap) (R := 0) (r := 2 * L + k + 3) (d := 1 / 2 ^ (k + 1)) (ε := 1 / 2 ^ k) h64 hcap
    (by positivity) ?_ ?_
  · simpa using this
  · have hN : (4 ^ (k + 3) : ℚ) ≤ N := by exact_mod_cast hN
    have e : (2 * (1 / 2 ^ (k + 1)) : ℚ) ^ 4 = 1 / (4 ^ k) ^ 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_succ]; field_simp; ring
    rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hN 2
    have p : (0 : ℚ) < (4 ^ k) ^ 2 := by positivity
    calc _ = (N : ℚ) * (2304 * (4 ^ k) ^ 2) := by ring
      _ ≤ N * (4 ^ (k + 3)) ^ 2 := mul_le_mul_of_nonneg_left (by rw [pow_add]; nlinarith) n0.le
      _ ≤ N * N ^ 2 := mul_le_mul_of_nonneg_left this n0.le
      _ = _ := by ring
  · have up : N ≤ 2 ^ (L + 1) := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N - 1)
      rw [← hL] at this; omega
    have up : (N : ℚ) ≤ 2 ^ (L + 1) := by exact_mod_cast up
    have : (N ^ 2 / 2 ^ (2 * L + k + 3 + 2) : ℚ) ≤ 1 / 2 ^ (k + 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (2 ^ (L + 1)) ^ 2 * 2 ^ (k + 3) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n0.le up 2) (by positivity)
        _ = _ := by ring
    calc _ ≤ 1 / 2 ^ (k + 1) + (((0 : ℕ) : ℚ) + 3) * (1 / 2 ^ (k + 3)) := by gcongr
      _ ≤ (1 : ℚ) / 2 ^ k := by
        rw [pow_succ, pow_add]
        have : (0 : ℚ) < 1 / 2 ^ k := by positivity
        field_simp; norm_num

/-- **Two hands, both directions**, for every deck of `4 ^ (k + 3) ≤ N ≤ 2 cap` cards, `ε = 2 ^ -k` and constant prices at
which a cut and a stack cost at least `(L + 1) / (cap - 1)` riffles: the plan takes `6 (2 L + k + 3)` riffles, five cuts, five
stacks and three carries, and nothing takes less time than `(N - 1) / (cap - 1)` times `L - 1/2 - ε (L² + 3 L + 8) / 2`
riffles.  For piles as large as the hand the riffles of the two are a factor of about six apart as the deck grows. -/
theorem two_hands_between {L : ℕ} (hcap : N ≤ 2 * cap) (k : ℕ) (hN : 4 ^ (k + 3) ≤ N)
    (hL : L = Nat.log 2 (N - 1)) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * (L + 1) ≤ (x + y) * (cap - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap N 0 0 ∧ as.tv N 0 0 ≤ ((1 / 2 ^ k : ℚ) : ℝ) ∧
      as.time (constant ρ x y c) N 0 = ρ * (6 * (2 * L + k + 3)) + 5 * (x + y) + 3 * c) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap N r r' →
      as.tv N r r' ≤ 1 / 2 ^ k →
        (ρ : ℝ) * ((N - 1) * (L - 1 / 2 - 1 / 2 ^ k * (L ^ 2 + 3 * L + 8) / 2)) ≤
          (cap - 1) * as.time (constant ρ x y c) N r := by
  have p4 : 0 < 4 ^ k := by positivity
  have h64 : 64 ≤ N := by rw [pow_add] at hN; omega
  refine ⟨?_, fun ι _ _ as r r' h tv => h.time_ge_passes (by omega) (by omega) (by positivity) tv hρ hc hL dear⟩
  obtain ⟨p, as, h1, h2, h3⟩ := (two_hands hcap k hN hL).time
  exact ⟨p, as, h1, h2, by rw [h3]; push_cast; ring⟩

end Shufflemath.HumanTime
