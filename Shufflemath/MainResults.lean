module

public import Shufflemath.HumanTime.StepsAsScript
public import Shufflemath.HumanTime.BigPile

@[expose] public section

/-!
# The main results

The statements here use only Mathlib and `Definitions.lean`.  The two notions to know:

* `Shuffles hand n ε st`: with at most `hand` cards in a riffle, the steps `st` can be done to `n` cards, and then every event about the order has the
  chance it has for a perfectly shuffled deck, up to `ε`.
* `st.cost prices [n]`: the seconds these steps take.

The proofs translate to the notions of `HumanTime/` (`StepsAsScript.lean`) and quote the theorems there.
-/

namespace Shufflemath.MainResults

open HumanTime FiniteDeck

/-! ### Two checks of the definitions -/

/-- A riffle by hand: three cards are cut off, and cards fall from the first, second, second, first and first packet. -/
example : riffle [false, true, true, false, false] [0, 1, 2, 3, 4] = [0, 3, 4, 1, 2] := by decide

/-- **Seven riffles of 52 cards** leave a distance between 0.3340 and 0.3341: the 0.334 that Bayer and Diaconis found in 1992. -/
theorem seven_riffles_of_52 : Shuffles 52 52 (3341 / 10000) [.riffle 0 7] ∧ ¬Shuffles 52 52 (3340 / 10000) [.riffle 0 7] := by
  have law : (3340 / 10000 : ℚ) < rifflePassTV 52 7 ∧ rifflePassTV 52 7 ≤ 3341 / 10000 := by
    simp only [rifflePassTV, localTVNum, eulerianCounts_eq, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  refine ⟨((one_pile_works (P := constant 0 0 0 0) (by norm_num) le_rfl law.2 rfl).shuffles (by norm_num)).cast (by norm_num), fun h => ?_⟩
  obtain ⟨as, r', play, tv, passes, cuts⟩ := h.script (by norm_num)
  rw [play.only_riffles (by norm_num) cuts, passes] at tv
  exact absurd (le_of_cast tv (by norm_num) : rifflePassTV 52 7 ≤ 3340 / 10000) (not_le.mpr law.1)

/-! ### Riffling the whole deck -/

/-- **Eleven riffles** get any deck of up to 100 cards within 1/10. -/
theorem whole_deck_tenth {n hand : ℕ} (h2 : 2 ≤ n) (h : n ≤ 100) (hold : n ≤ hand) : Shuffles hand n (1 / 10) [.riffle 0 11] :=
  ((whole_deck ⟨h2, h⟩ hold (constant 0 0 0 0)).2.shuffles (by omega)).cast (by norm_num)

/-- **Nine riffles** get it within 1/3. -/
theorem whole_deck_third {n hand : ℕ} (h2 : 2 ≤ n) (h : n ≤ 100) (hold : n ≤ hand) : Shuffles hand n (1 / 3) [.riffle 0 9] :=
  ((whole_deck ⟨h2, h⟩ hold (constant 0 0 0 0)).1.shuffles (by omega)).cast (by norm_num)

/-- **At 99 and 100 cards, fewer than eleven riffles are not enough** for 1/10, if there is no cut in between. -/
theorem ten_riffles_fail {n hand : ℕ} (hn : n = 99 ∨ n = 100) {st : Steps} (only : st.cuts = 0) (few : st.riffles ≤ 10) :
    ¬Shuffles hand n (1 / 10) st := fun h => by
  obtain ⟨as, r', play, tv, passes, cuts⟩ := h.script (by omega)
  rw [play.only_riffles (by omega) (cuts.trans only), passes] at tv
  exact absurd (le_of_cast tv (by norm_num) : rifflePassTV n st.riffles ≤ 1 / 10) (not_le.mpr ((hundred_riffles hn).2 _ (by omega)))

/-- **Seven riffles leave 99 or 100 cards further than 0.74 from random.** -/
theorem seven_riffles_fail {n hand : ℕ} (hn : n = 99 ∨ n = 100) : ¬Shuffles hand n (74 / 100) [.riffle 0 7] := fun h => by
  obtain ⟨as, r', play, tv, passes, cuts⟩ := h.script (by omega)
  rw [play.only_riffles (by omega) cuts, passes] at tv
  exact absurd (le_of_cast tv (by norm_num) : rifflePassTV n 7 ≤ 74 / 100) (not_le.mpr (seven_riffles hn))

/-! ### Half the deck at a time -/

/-- Split `n` cards into halves A and B, riffle each `a` times, swap, `b` times, swap, `c` times, put A on B.  In a swap the top parts become the
new A, the bottom parts the new B, and what was in A lies on top both times. -/
def halves (n a b c : ℕ) : Steps :=
  let A := (n + 1) / 2     -- cards in A, one more than in B if `n` is odd
  let k := A / 2           -- cards of B that go to A, and as many of A that go to B
  [.cut 0 A, .riffle 0 a, .riffle 1 a,
    .cut 1 k, .cut 0 (A - k), .move 2 1, .stack 0 1, .stack 1 2, .riffle 0 b, .riffle 1 b,
    .cut 1 k, .cut 0 (A - k), .move 1 2, .stack 0 1, .stack 1 2, .riffle 0 c, .riffle 1 c,    -- `move 1 2` and `move 2 1` are the same exchange
    .stack 0 1]

/-- **7, 11 and 7 riffles of each half: within 1/10, for every deck of 51 to 100 cards.** -/
theorem half_deck_tenth {n : ℕ} (hn : 51 ≤ n ∧ n ≤ 100) : Shuffles 50 n (1 / 10) (halves n 7 11 7) := by
  have same : ∀ n ≤ 100, 51 ≤ n → (halfDeck n 7 11 7).say [0] = (halves n 7 11 7).expand ∧ (halfDeck n 7 11 7).seats [0] = [0] ∧
      (halves n 7 11 7).Ok 50 [n] [n] := by decide +kernel
  obtain ⟨said, ends, ok⟩ := same n hn.2 hn.1
  obtain ⟨play, tv, -⟩ := HumanTime.half_deck_tenth hn
  exact (shuffles_iff (by omega)).mpr ⟨ok, by rw [play.steps_tv (by omega) said ends]; exact tv.trans (by norm_num)⟩

/-- **7, 9 and 6 riffles of each half: within 1/3.** -/
theorem half_deck_third {n : ℕ} (hn : 51 ≤ n ∧ n ≤ 100) : Shuffles 50 n (1 / 3) (halves n 7 9 6) := by
  have same : ∀ n ≤ 100, 51 ≤ n → (halfDeck n 7 9 6).say [0] = (halves n 7 9 6).expand ∧ (halfDeck n 7 9 6).seats [0] = [0] ∧
      (halves n 7 9 6).Ok 50 [n] [n] := by decide +kernel
  obtain ⟨said, ends, ok⟩ := same n hn.2 hn.1
  obtain ⟨play, tv, -⟩ := HumanTime.half_deck_third hn
  exact (shuffles_iff (by omega)).mpr ⟨ok, by rw [play.steps_tv (by omega) said ends]; exact tv.trans (by norm_num)⟩

/-- What the routine costs at constant prices. -/
theorem halves_cost (n a b c : ℕ) (ρ x y m : ℚ) :
    (halves n a b c).cost (constant ρ x y m) [n] = 2 * (a + b + c) * ρ + 5 * x + 5 * y + 2 * m := by
  simp only [halves, Steps.cost, Step.cost, constant]; ring

/-- **At every price the routine for 99 or 100 cards takes at most 50/11 times as long as the fastest way**, if carrying a packet costs no more than a
cut and a stack. -/
theorem half_deck_factor {n : ℕ} (hn : n = 99 ∨ n = 100) {ρ x y m : ℚ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (cheap : m ≤ x + y) {st : Steps}
    (h : Shuffles 50 n (1 / 10) st) : (halves n 7 11 7).cost (constant ρ x y m) [n] ≤ 50 / 11 * st.cost (constant ρ x y m) [n] := by
  have least : 11 ≤ st.riffles ∧ 4 ≤ st.cuts := by
    obtain ⟨as, r', play, tv, passes, cuts⟩ := h.script (by omega)
    have tv : as.tv n 0 r' ≤ (1 / 3 : ℚ) := tv.trans (by norm_num)
    rw [← passes, ← cuts]
    rcases hn with rfl | rfl
    · exact needs_99 play tv
    · exact needs_100 play tv
  have a := mul_le_mul_of_nonneg_left (by exact_mod_cast least.1 : (11 : ℚ) ≤ st.riffles) hρ
  have b := mul_le_mul_of_nonneg_left (by exact_mod_cast least.2 : (4 : ℚ) ≤ st.cuts) (hm.trans cheap)
  have t := h.cost_ge (ρ := ρ) (x := x) (y := y) hm
  rw [halves_cost]
  push_cast
  linarith

/-! ### Habits -/

/-- **Without riffles there is no randomness**, whatever is cut, dealt into piles and put together. -/
theorem no_riffles {n hand : ℕ} {ε : ℝ} (hn : 0 < n) {st : Steps} (none : st.riffles = 0) (small : ε < 1 - 1 / n.factorial) :
    ¬Shuffles hand n ε st := fun h => by
  obtain ⟨as, r', play, tv, passes, -⟩ := h.script hn
  exact absurd ((play.no_riffles (passes.trans none)).trans tv) (not_le.mpr small)

/-- **One swap is never enough**: with three cuts (the deck, and each half once) 99 or 100 cards stay further than 1/3 from random, however often
packets of up to 50 cards are riffled. -/
theorem one_swap {n : ℕ} (hn : n = 99 ∨ n = 100) {st : Steps} (three : st.cuts ≤ 3) : ¬Shuffles 50 n (1 / 3) st := fun h => by
  obtain ⟨as, r', play, tv, -, cuts⟩ := h.script (by omega)
  exact absurd tv (not_le.mpr (HumanTime.one_swap play (by norm_num) (by omega) (cuts.trans_le three)))

/-! ### Time -/

/-- 3 seconds a riffle, 2 a cut, 2 a stack, 1 for carrying a packet. -/
def prices : Profile := constant 3 2 2 1

/-- Some steps shuffle `n` cards up to `ε` in `U` seconds, and no steps do it in less than `L`. -/
def TimeBetween (hand n : ℕ) (ε : ℚ) (L U : ℚ) : Prop :=
  (∃ st, Shuffles hand n ε st ∧ st.cost prices [n] = U) ∧ ∀ st, Shuffles hand n ε st → L ≤ st.cost prices [n]

/-- A row of the catalogue; `most` is a number of cuts that alone take the time `L`. -/
lemma TimeBetween.of_catalogue (at_ most : ℕ) (h : at_ < catalogue.length) {n : ℕ} {ε L U : ℚ}
    (check : catalogue[at_].cards = n ∧ catalogue[at_].ε = ε ∧ catalogue[at_].cap = 50 ∧ 0 < n ∧ catalogue[at_].plan.seats [0] = [0] ∧
      (catalogue[at_].plan.say [0]).Ok 50 [n] [n] ∧ (catalogue[at_].plan.say [0]).cost prices [n] = U ∧
      Enough catalogue[at_].low 3 (2 + 2) L most) : TimeBetween 50 n ε L U := by
  have g := catalogue_good _ (List.getElem_mem h)
  obtain ⟨rfl, rfl, cap, n0, ends, ok, cost, enough⟩ := check
  exact ⟨g.steps n0 le_rfl ends ok cost, fun _ st => (g.fastest most n0 cap.ge le_rfl le_rfl enough).steps n0 zero_le_one st⟩

set_option maxRecDepth 1000000 in
lemma thousand_third : TimeBetween 50 1000 (1 / 3) 713 6406 := .of_catalogue 24 179 (by decide) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma thousand_tenth : TimeBetween 50 1000 (1 / 10) 881 6904 := .of_catalogue 25 221 (by decide) (by decide +kernel)

/-- **The table in the README**, for hands of 50 cards. -/
theorem times :
    TimeBetween 50 52 (1 / 3) 23 56 ∧ TimeBetween 50 52 (1 / 10) 23 72 ∧
    TimeBetween 50 99 (1 / 3) 49 154 ∧ TimeBetween 50 99 (1 / 10) 49 172 ∧
    TimeBetween 50 100 (1 / 3) 49 154 ∧ TimeBetween 50 100 (1 / 10) 49 172 ∧
    TimeBetween 50 200 (1 / 3) 91 454 ∧ TimeBetween 50 200 (1 / 10) 115 511 ∧
    TimeBetween 50 500 (1 / 3) 300 1816 ∧ TimeBetween 50 500 (1 / 10) 376 2628 ∧
    TimeBetween 50 1000 (1 / 3) 713 6406 ∧ TimeBetween 50 1000 (1 / 10) 881 6904 :=
  ⟨.of_catalogue 0 6 (by decide) (by decide +kernel),
    .of_catalogue 1 6 (by decide) (by decide +kernel),
    .of_catalogue 4 13 (by decide) (by decide +kernel),
    .of_catalogue 5 13 (by decide) (by decide +kernel),
    .of_catalogue 8 13 (by decide) (by decide +kernel),
    .of_catalogue 9 13 (by decide) (by decide +kernel),
    .of_catalogue 12 23 (by decide) (by decide +kernel),
    .of_catalogue 13 29 (by decide) (by decide +kernel),
    .of_catalogue 16 75 (by decide) (by decide +kernel),
    .of_catalogue 17 94 (by decide) (by decide +kernel), thousand_third, thousand_tenth⟩

/-- **Whoever can riffle 99 or 100 cards at once** needs 33 seconds with eleven riffles, and nothing takes less than 19. -/
theorem times_whole_deck : TimeBetween 100 99 (1 / 10) 19 33 ∧ TimeBetween 100 100 (1 / 10) 19 33 := by
  refine ⟨⟨⟨[.riffle 0 11], (whole_deck ⟨by norm_num, by norm_num⟩ (by norm_num) prices).2.shuffles (by norm_num), by decide +kernel⟩, fun st h => ?_⟩,
    ⟨⟨[.riffle 0 11], (whole_deck ⟨by norm_num, by norm_num⟩ (by norm_num) prices).2.shuffles (by norm_num), by decide +kernel⟩, fun st h => ?_⟩⟩
  · refine (at_least (low := [(1, 11, 11), (98, 6, 425)]) 5 (by norm_num) le_rfl (List.forall_mem_cons.mpr
      ⟨known_riffles (by norm_num) (hundred_riffles (.inl rfl)).2, List.forall_mem_cons.mpr
        ⟨known_gaps 4 424 [99, 59, 33, 18, 10] (by norm_num) (by decide +kernel), List.forall_mem_nil _⟩⟩) (by decide +kernel)).steps
      (by norm_num) zero_le_one h
  · refine (at_least (low := [(1, 11, 11), (99, 6, 430)]) 5 (by norm_num) le_rfl (List.forall_mem_cons.mpr
      ⟨known_riffles (by norm_num) (hundred_riffles (.inr rfl)).2, List.forall_mem_cons.mpr
        ⟨known_gaps 4 429 [100, 60, 34, 19, 10] (by norm_num) (by decide +kernel), List.forall_mem_nil _⟩⟩) (by decide +kernel)).steps
      (by norm_num) zero_le_one h

/-! ### Big piles, and any order at the start -/

/-- **It does not matter how the deck was sorted**: from any order at the start, every event is as likely as it should be, up to `ε`. -/
theorem any_start {hand n : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) (σ : Equiv.Perm (Fin n)) (E : Set (List ℕ)) :
    |st.chance (deck σ) E - fairChance n E| ≤ ε := h.any_start σ E

/-- **Fillers do no harm.**  Fill `m` cards up to `n`, shuffle, and skip the fillers when they are drawn.  Then every event about the order of the real
cards, such as all draws of all games until the pile runs out, is as likely as it should be, up to `ε`. -/
theorem fillers {hand n m : ℕ} {ε : ℝ} {st : Steps} (h : Shuffles hand n ε st) (hm : m ≤ n) (E : Set (List ℕ)) :
    |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ ε := h.fillers hm E

/-- How long a pile of `m` cards takes: that of 100, 200, 500 or 1000 cards. -/
def secondsFor (m a b c d : ℕ) : ℕ := if m ≤ 100 then a else if m ≤ 200 then b else if m ≤ 500 then c else d

lemma pile {m a b c d : ℕ} {ε L₁ L₂ L₃ L₄ : ℚ} (hm : m ≤ 1000) (h₁ : TimeBetween 50 100 ε L₁ a) (h₂ : TimeBetween 50 200 ε L₂ b)
    (h₃ : TimeBetween 50 500 ε L₃ c) (h₄ : TimeBetween 50 1000 ε L₄ d) :
    ∃ (n : ℕ) (st : Steps), m ≤ n ∧ st.Ok 50 [n] [n] ∧ st.cost prices [n] = secondsFor m a b c d ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ ε := by
  have use : ∀ {n : ℕ} {L U : ℚ}, m ≤ n → TimeBetween 50 n ε L U → ∃ (n : ℕ) (st : Steps), m ≤ n ∧ st.Ok 50 [n] [n] ∧ st.cost prices [n] = U ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ ε := fun le h => by
    obtain ⟨⟨st, s, cost⟩, -⟩ := h
    exact ⟨_, st, le, s.ok, cost, s.fillers le⟩
  unfold secondsFor
  split_ifs with x y z
  exacts [use x h₁, use y h₂, use z h₃, use hm h₄]

/-- **Any pile of up to 1000 cards**, with fillers and hands of 50 cards: every question about the real cards within 1/3 ... -/
theorem big_pile_third {m : ℕ} (hm : m ≤ 1000) : ∃ (n : ℕ) (st : Steps), m ≤ n ∧ st.Ok 50 [n] [n] ∧
    st.cost prices [n] = secondsFor m 154 454 1816 6406 ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ (1 / 3 : ℚ) := by
  obtain ⟨-, -, -, -, h₁, -, h₂, -, h₃, -, h₄, -⟩ := times
  exact pile hm (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)

/-- ... and within 1/10. -/
theorem big_pile_tenth {m : ℕ} (hm : m ≤ 1000) : ∃ (n : ℕ) (st : Steps), m ≤ n ∧ st.Ok 50 [n] [n] ∧
    st.cost prices [n] = secondsFor m 172 511 2628 6904 ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ (1 / 10 : ℚ) := by
  obtain ⟨-, -, -, -, -, h₁, -, h₂, -, h₃, -, h₄⟩ := times
  exact pile hm (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)

end Shufflemath.MainResults
