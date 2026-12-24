module

public import Shufflemath.HumanTime.Halves
public import Shufflemath.HumanTime.OneHand
public import Shufflemath.HumanTime.Sizes

@[expose] public section

/-!
# Two hands, both directions

A deck of `N = 4 q` cards in two piles of `2 q ≤ cap`: riffle both piles, exchange `q` cards, and repeat.
`two_hands_reaches` prices any number of exchanges.  Since the exchange chain mixes at a rate that improves with `N`
(`halves_powers`), two exchanges are enough for `ε = 2 ^ -k` once `N ≥ 8 · 4 ^ k` (`two_hands`): about `12 log₂ N`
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

variable {q : ℕ}

/-- The pile of a place. -/
def side (q : ℕ) (x : Fin (4 * q)) : Fin 2 := if (x : ℕ) < 2 * q then 0 else 1

lemma card_places {N a b : ℕ} (hb : b ≤ N) : #(univ.filter fun x : Fin N => a ≤ x ∧ x < b) = b - a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun x _ => x) (fun x hx => by simpa using hx) (fun x _ y _ h => Fin.ext h) fun x hx => ?_
  have hx := mem_Ico.mp hx
  exact ⟨⟨x, by omega⟩, by simpa using hx, rfl⟩

lemma room_side (i : Fin 2) : room (side q) i = 2 * q := by
  have a := card_places (N := 4 * q) (a := 0) (b := 2 * q) (by omega)
  have b := card_places (N := 4 * q) (a := 2 * q) (b := 4 * q) le_rfl
  fin_cases i
  · refine Eq.trans (congrArg Finset.card (filter_congr fun x _ => ?_)) a
    simp [side]
  · refine Eq.trans (congrArg Finset.card (filter_congr fun x _ => ?_)) (b.trans (by omega))
    have := x.isLt
    simp [side]

/-- The exchange of `q` cards. -/
noncomputable abbrev swapHalves (q : ℕ) : Deck (4 * q) :=
  twoPileSwap (4 * q) (2 * q) q (by omega) (by omega) (by omega)

lemma room_exchange (i j : Fin 2) : room (fun x => (side q (swapHalves q x), side q x)) (i, j) = q := by
  have v := swap_val (N := 4 * q) (m := 2 * q) (k := q) (by omega) (by omega) (by omega)
  have go : ∀ a b, b ≤ 4 * q → b - a = q →
      (∀ x : Fin (4 * q), (side q (swapHalves q x), side q x) = (i, j) ↔ a ≤ (x : ℕ) ∧ (x : ℕ) < b) →
      room (fun x => (side q (swapHalves q x), side q x)) (i, j) = q := fun a b hb e h =>
    (congrArg Finset.card (filter_congr fun x _ => h x)).trans ((card_places hb).trans e)
  fin_cases i <;> fin_cases j
  · refine go 0 q (by omega) (by omega) fun x => ?_
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine go (2 * q) (3 * q) (by omega) (by omega) fun x => ?_
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine go q (2 * q) (by omega) (by omega) fun x => ?_
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega
  · refine go (3 * q) (4 * q) (by omega) (by omega) fun x => ?_
    have := x.isLt
    simp only [side, v, Prod.mk.injEq]; split_ifs <;> simp <;> omega

/-- `R + 2` exchanges bring the ideal chain within `d` of uniform. -/
lemma halves_mixes (hq : 0 < q) (hs : ∑ i, caps (4 * q) (2 * q) i = 4 * q) {R : ℕ} {d : ℚ} (d0 : 0 ≤ d)
    (hd : (64 : ℚ) ^ (R + 1) * (4 * q) ≤ (2 * d) ^ 4 * ((4 * q) ^ 3) ^ (R + 1)) :
    Mixes hs (swapHalves q) fun k => if k = R + 2 then d else 1 := by
  have inv : swapHalves q * swapHalves q = 1 := swap_mul_self (by omega) (by omega) (by omega)
  refine mixes_of_round (u := side q) hs (fun i j => ?_) inv fun k => ?_
  · have : (posn hs i j : ℕ) = prefixCap 2 (caps (4 * q) (2 * q)) i + j := rfl
    have lt := j.isLt
    fin_cases i
    · have p : prefixCap 2 (caps (4 * q) (2 * q)) 0 = 0 := by simp [prefixCap]
      have lt : (j : ℕ) < 2 * q := lt
      simp only [side]; simp_all
    · have p : prefixCap 2 (caps (4 * q) (2 * q)) 1 = 2 * q := by simp [prefixCap]
      simp only [side]; simp_all
  by_cases hk : k = R + 2
  swap
  · left; simp [hk]
  right
  subst hk
  refine ⟨by omega, ?_⟩
  rw [ite_eq_left rfl]
  have q0 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set n : ℝ := 4 * q with hn
  have n4 : 4 ≤ n := by linarith
  have pw := halves_powers hq inv room_side room_exchange rfl (halves_total hq) R
  have c2 : (((4 * q).choose 2 : ℕ) : ℝ) = n * (n - 1) / 2 := by rw [Nat.cast_choose_two]; push_cast; ring
  have s0 := Real.sqrt_nonneg n
  have ss : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  have rate : 3 * Real.sqrt n / ((4 * q).choose 2 : ℕ) ≤ 8 * Real.sqrt n / n ^ 2 := by
    rw [c2, div_le_div_iff₀ (by nlinarith) (by positivity)]
    have : 0 ≤ Real.sqrt n * (n * (n - 4)) := mul_nonneg s0 (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have hd := (Rat.cast_le (K := ℝ)).mpr hd
  push_cast at hd
  rw [← hn] at hd
  have d0 : (0 : ℝ) ≤ d := by exact_mod_cast d0
  have key : (3 * Real.sqrt n / ((4 * q).choose 2 : ℕ)) ^ (R + 1) * Real.sqrt n ≤ (2 * d) ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) rate _) s0).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity) ?_
    have e : ((8 * Real.sqrt n / n ^ 2) ^ (R + 1) * Real.sqrt n) ^ 2 = 64 ^ (R + 1) * n / (n ^ 3) ^ (R + 1) := by
      rw [mul_pow, ss, ← pow_mul, mul_comm (R + 1) 2, pow_mul, div_pow, mul_pow, ss]
      have : (8 : ℝ) ^ 2 * n / (n ^ 2) ^ 2 = 64 / n ^ 3 := by
        have : n ≠ 0 := by linarith
        field_simp; norm_num
      rw [this, div_pow]; ring
    rw [e, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := hd
      _ = _ := by ring
  have := Real.sqrt_le_iff.mpr ⟨by linarith, pw.trans key⟩
  linarith

/-! ### The plan -/

variable {N m k cap : ℕ}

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
lemma rounds_runs (hq : 0 < q) (hcap : 2 * q ≤ cap) (r n : ℕ) (b c : Fin 4) (hbc : b = 2 ∧ c = 1 ∨ b = 1 ∧ c = 2) :
    Script.Runs cap Action.tallyOf (rounds (2 * q) q (r, r) (List.replicate n (r, r)) 0 b c 3) (two b (2 * q) (2 * q))
      (onlySize 0 (4 * q)) (2 * (n + 1) * r, 2 * n, 2 * n + 1, if b = 2 then n + n / 2 else n + (n + 1) / 2) := by
  have ph : ∀ b : Fin 4, b ≠ 0 → Script.Runs cap Action.tallyOf (phase 0 b (r, r)) (two b (2 * q) (2 * q))
      (two b (2 * q) (2 * q)) (r + r, 0, 0, 0) := fun b hb => by
    have p : ∀ i : Fin 4, i = 0 ∨ i = b → Script.Runs cap Action.tallyOf (List.replicate r (.riffle i)) (two b (2 * q) (2 * q))
        (two b (2 * q) (2 * q)) (r, 0, 0, 0) := fun i hi => by
      have v : two b (2 * q) (2 * q) i = 2 * q := by
        rcases hi with rfl | rfl <;> simp [two, onlySize, hb.symm]
      have := Script.Runs.passes (f := Action.tallyOf) (cap := cap) (i := i) (s := two b (2 * q) (2 * q))
        (by omega) (by omega) r
      simpa [Action.weigh] using this
    exact (p 0 (.inl rfl)).append (p b (.inr rfl))
  induction n generalizing b c with
  | zero =>
    have b0 : b ≠ 0 := by rcases hbc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have e : Script.Runs cap Action.tallyOf [.stack 0 b] (two b (2 * q) (2 * q)) (onlySize 0 (4 * q)) (0, 0, 1, 0) := by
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
    have ex : Script.Runs cap Action.tallyOf (exchange 0 b c 3 (2 * q) q) (two b (2 * q) (2 * q)) (two c (2 * q) (2 * q))
        (0, 2, 2, if b = 2 then 1 else 2) := by
      have e : 2 * q - (2 * q - q) = q := by omega
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩
      · simp [exchange, Script.Ok, Action.Ok, Action.after, two, onlySize]; omega
      · funext x; fin_cases x <;> simp [exchange, Script.after, Action.after, two, onlySize]; omega
      · simp [exchange, Script.sumOf, Action.weigh, Action.after, apart_four, two, onlySize, e, hq.ne']
      · simp [exchange, Script.Ok, Action.Ok, Action.after, two, onlySize]; omega
      · funext x; fin_cases x <;> simp [exchange, Script.after, Action.after, two, onlySize]; omega
      · simp [exchange, Script.sumOf, Action.weigh, Action.after, apart_four, two, onlySize, e, hq.ne']
    have := (ph b b0).append (ex.append (ih c b (by tauto)))
    rw [List.replicate_succ]
    refine ⟨this.ok, this.after, this.sum.trans ?_⟩
    simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, ?_⟩
    rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega

/-- **Two hands.**  `R + 2` exchanges, with `r` riffles of both piles before, between and after them. -/
theorem two_hands_reaches (hq : 0 < q) (hcap : 2 * q ≤ cap) {R r : ℕ} {d ε : ℚ} (d0 : 0 ≤ d)
    (hd : (64 : ℚ) ^ (R + 1) * (4 * q) ≤ (2 * d) ^ 4 * ((4 * q) ^ 3) ^ (R + 1))
    (hε : d + (R + 3) * (2 * (2 * q * (2 * q - 1) / 2 ^ (r + 1))) ≤ ε) :
    Reaches cap (4 * q) ε (2 * (R + 3) * r, 2 * R + 5, 2 * R + 5, R + 2 + (R + 2) / 2) := by
  have start : Script.Runs cap Action.tallyOf [.cut 0 2 (2 * q)] (onlySize (0 : Fin 4) (4 * q)) (two 2 (2 * q) (2 * q))
      (0, 1, 0, 0) := by
    refine ⟨⟨⟨by decide, by simp [onlySize], by omega, by simp [onlySize]; omega⟩, trivial⟩, ?_, ?_⟩
    · funext x; fin_cases x <;> simp [Script.after, Action.after, two, onlySize]; omega
    · simp [Script.sumOf, Action.weigh, apart_four, onlySize]
  have run := start.append (rounds_runs hq hcap r (R + 2) 2 1 (.inl ⟨rfl, rfl⟩))
  obtain ⟨plays, sum⟩ := run.plays Script.tally_lens (b := 0) fun i hi => by simp [onlySize, hi]
  refine ⟨3, _, plays, ?_, sum.trans ?_⟩
  · have hs : ∑ i, caps (4 * q) (2 * q) i = 4 * q := twoPilePartition_sum _ _ (by omega)
    refine (twoPiles_tv_le' (by omega) (by omega) (by omega) (by omega) (halves_mixes hq hs d0 hd) plays).trans
      (Rat.cast_le.mpr (le_trans ?_ hε))
    rw [List.length_replicate, ite_eq_left rfl]
    have one : phaseTV (4 * q) (2 * q) (r, r) ≤ 2 * (2 * q * (2 * q - 1) / 2 ^ (r + 1)) := by
      have := rifflePassTV_le (show 0 < 2 * q by omega) r
      push_cast at this
      rw [phaseTV, show 4 * q - 2 * q = 2 * q by omega]; linarith
    rw [← List.replicate_succ, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℚ) (R + 2 + 1))
    push_cast at this ⊢
    linarith
  · simp only [Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨by ring, by ring, by ring, by simp⟩

/-- **Two exchanges are enough**, for `ε = 2 ^ -k` and every deck of `N = 4 q ≥ 8 · 4 ^ k` cards that fits in two
hands: with `L = ⌊log₂ (N - 1)⌋`, `6 (2 L + k + 3)` riffles, five cuts, five stacks and three carried packets. -/
theorem two_hands {L : ℕ} (hcap : 2 * q ≤ cap) (k : ℕ) (hN : 8 * 4 ^ k ≤ 4 * q) (hL : L = Nat.log 2 (4 * q - 1)) :
    Reaches cap (4 * q) (1 / 2 ^ k) (6 * (2 * L + k + 3), 5, 5, 3) := by
  have p4 : 0 < 4 ^ k := by positivity
  have hq : 0 < q := by omega
  have q0 : (0 : ℚ) < q := by exact_mod_cast hq
  have := two_hands_reaches (cap := cap) (R := 0) (r := 2 * L + k + 3) (d := 1 / 2 ^ (k + 1)) (ε := 1 / 2 ^ k) hq hcap
    (by positivity) ?_ ?_
  · simpa using this
  · have hN : (8 * 4 ^ k : ℚ) ≤ 4 * q := by exact_mod_cast hN
    have e : (2 * (1 / 2 ^ (k + 1)) : ℚ) ^ 4 = 1 / (4 ^ k) ^ 2 := by
      rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, pow_succ]; field_simp; ring
    rw [e, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ (by positivity) hN 2
    calc _ = 4 * (q : ℚ) * (8 * 4 ^ k) ^ 2 := by ring
      _ ≤ 4 * q * (4 * q) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · have up : 2 * q ≤ 2 ^ L := by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (4 * q - 1)
      rw [← hL, pow_succ] at this; omega
    have up : (2 * q : ℚ) ≤ 2 ^ L := by exact_mod_cast up
    have sq : (2 * q * (2 * q - 1) : ℚ) ≤ 2 ^ L * 2 ^ L := by nlinarith
    have : (2 * q * (2 * q - 1) / 2 ^ (2 * L + k + 3 + 1) : ℚ) ≤ 1 / 2 ^ (k + 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ 2 ^ L * 2 ^ L * 2 ^ (k + 4) := mul_le_mul_of_nonneg_right sq (by positivity)
        _ = _ := by ring
    calc _ ≤ 1 / 2 ^ (k + 1) + (((0 : ℕ) : ℚ) + 3) * (2 * (1 / 2 ^ (k + 4))) := by gcongr
      _ ≤ (1 : ℚ) / 2 ^ k := by
        rw [pow_succ, pow_add]
        have : (0 : ℚ) < 1 / 2 ^ k := by positivity
        field_simp; norm_num

/-- **Two hands, both directions**, for constant prices at which a cut and a stack cost at least `(L + 1) / (cap - 1)`
riffles: the plan takes `6 (2 L + k + 3)` riffles, five cuts, five stacks and three carries, and nothing takes less time
than `(N - 1) / (cap - 1)` times `L - 1/2 - ε (L² + 3 L + 8) / 2` riffles.  For piles as large as the hand
the riffles of the two are a factor of about six apart as the deck grows. -/
theorem two_hands_between {L : ℕ} (hcap : 2 * q ≤ cap) (k : ℕ) (hN : 8 * 4 ^ k ≤ 4 * q)
    (hL : L = Nat.log 2 (4 * q - 1)) {ρ x y c : ℚ} (hρ : 0 ≤ ρ) (hc : 0 ≤ c) (dear : ρ * (L + 1) ≤ (x + y) * (cap - 1)) :
    (∃ (p : ℕ) (as : Script (Fin (p + 1))), as.Plays cap (4 * q) 0 0 ∧ as.tv (4 * q) 0 0 ≤ ((1 / 2 ^ k : ℚ) : ℝ) ∧
      as.time (constant ρ x y c) (4 * q) 0 = ρ * (6 * (2 * L + k + 3)) + 5 * (x + y) + 3 * c) ∧
    ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (as : Script ι) (r r' : ι), as.Plays cap (4 * q) r r' →
      as.tv (4 * q) r r' ≤ 1 / 2 ^ k →
        (ρ : ℝ) * ((4 * q - 1) * (L - 1 / 2 - 1 / 2 ^ k * (L ^ 2 + 3 * L + 8) / 2)) ≤
          (cap - 1) * as.time (constant ρ x y c) (4 * q) r := by
  have p4 : 0 < 4 ^ k := by positivity
  refine ⟨?_, fun ι _ _ as r r' h tv => ?_⟩
  · obtain ⟨p, as, h1, h2, h3⟩ := (two_hands hcap k hN hL).time
    exact ⟨p, as, h1, h2, by rw [h3]; push_cast; ring⟩
  · have := h.time_ge_passes (by omega) (by omega) (by positivity) tv hρ hc hL dear
    push_cast at this
    exact this

end Shufflemath.HumanTime
