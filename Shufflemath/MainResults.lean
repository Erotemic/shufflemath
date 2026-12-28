module

public import Shufflemath.HumanTime.StepsAsScript
public import Shufflemath.HumanTime.BigPile
public import Shufflemath.HumanTime.Miscounted
public import Shufflemath.HumanTime.ShorterHalves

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
    simp only [rifflePassTV, localTVNum, labelFiberNum, Nat.choose_eq_descFactorial_div_factorial]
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

/-- Split `n` cards into halves A and B, riffle each `a` times, swap, `b` times, swap, `c` times, put A on B. The optional argument `right` changes the middle batch of B. In a swap the top parts become the
new A, the bottom parts the new B, and what was in A lies on top both times. -/
def halves (n a b c : ℕ) (right : ℕ := b) : Steps :=
  let A := (n + 1) / 2     -- cards in A, one more than in B if `n` is odd
  let k := A / 2           -- cards of B that go to A, and as many of A that go to B
  [.cut 0 A, .riffle 0 a, .riffle 1 a,
    .cut 1 k, .cut 0 (A - k), .move 2 1, .stack 0 1, .stack 1 2, .riffle 0 b, .riffle 1 right,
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

/-- `k` cards instead of `n`: at most `e` too many or too few. -/
def AtMostOff (e n k : ℕ) : Prop := k ≤ n + e ∧ n ≤ k + e

/-- 7, 11 and 7 riffles as in `halves`, whatever the cuts: `m` cards in A at first; in the first swap A keeps `a` cards on top and gets `c`, in the
second `a'` and `c'`. -/
def looseHalves (m a c a' c' : ℕ) : Steps :=
  [.cut 0 m, .riffle 0 7, .riffle 1 7,
    .cut 1 c, .cut 0 a, .move 2 1, .stack 0 1, .stack 1 2, .riffle 0 11, .riffle 1 11,
    .cut 1 c', .cut 0 a', .move 1 2, .stack 0 1, .stack 1 2, .riffle 0 7, .riffle 1 7,
    .stack 0 1]

/-- All five cuts are in the middle of the pile that is cut, but for at most `e` cards. -/
structure CutsOff (e n m a c a' c' : ℕ) : Prop where
  deck : AtMostOff e ((n + 1) / 2) m
  first_A : AtMostOff e ((m + 1) / 2) a
  first_B : AtMostOff e ((n - m) / 2) c
  second_A : AtMostOff e ((a + c + 1) / 2) a'
  second_B : AtMostOff e ((n - (a + c)) / 2) c'

lemma CutsOff.miscount {e n m a c a' c' : ℕ} (h : CutsOff e n m a c a' c') : Miscount e n m a c a' c' :=
  ⟨h.deck, h.first_A, h.first_B, h.second_A, h.second_B⟩

lemma loose_ok {hand n m a c a' c' : ℕ} (hm : 2 ≤ m ∧ m ≤ hand) (hn : 2 ≤ n - m ∧ n - m ≤ hand) (ha : 0 < a ∧ a < m) (hc : 0 < c ∧ c < n - m)
    (h1 : 2 ≤ a + c ∧ a + c ≤ hand) (h2 : 2 ≤ n - (a + c) ∧ n - (a + c) ≤ hand) (ha' : 0 < a' ∧ a' < a + c) (hc' : 0 < c' ∧ c' < n - (a + c))
    (h3 : 2 ≤ a' + c' ∧ a' + c' ≤ hand) (h4 : 2 ≤ n - (a' + c') ∧ n - (a' + c') ≤ hand) : (looseHalves m a c a' c').Ok hand [n] [n] := by
  have s1 : m - a + (n - m - c) = n - (a + c) := by omega
  have s2 : a + c - a' + (n - (a + c) - c') = n - (a' + c') := by omega
  have s3 : a' + c' + (n - (a' + c')) = n := by omega
  have lt : m < n := by omega
  simp [looseHalves, Steps.Ok, Step.Ok, Step.sizes, s1, s2, s3, lt, hm, hn, ha, hc, h1, h2, ha', hc', h3, h4]
  omega

lemma loose_said (m a c a' c' : ℕ) : (miscounted m a c a' c' 7 (11, 11) 7).say [0] = (looseHalves m a c a' c').expand ∧
    (miscounted m a c a' c' 7 (11, 11) 7).seats [0] = [0] := by
  constructor <;> simp [miscounted, looseHalves, phase, tradeScript, Script.say, Script.seats, Action.say, Action.seats, Steps.expand, List.replicate]

lemma loose_shuffles {e n m a c a' c' : ℕ} {ε : ℝ} (e2 : e ≤ 2) (hn : 51 ≤ n ∧ n ≤ 100) (h : CutsOff e n m a c a' c')
    (tv : (miscounted m a c a' c' 7 (11, 11) 7).tv n 0 0 ≤ ε) : Shuffles 54 n ε (looseHalves m a c a' c') := by
  obtain ⟨said, ends⟩ := loose_said m a c a' c'
  refine (shuffles_iff (by omega)).mpr ⟨?_, by rw [(h.miscount.plays e2 hn).steps_tv (by omega) said ends]; exact tv⟩
  obtain ⟨⟨s1, s2, s3, s4⟩, ⟨a1, a2, a3, a4⟩, ⟨p1, p2, p3, p4⟩, ⟨b1, b2, b3, b4⟩, q1, q2, q3, q4⟩ := h.miscount.sizes e2 hn
  have top : (n + 1) / 2 + 2 * e ≤ 54 := by omega
  exact loose_ok ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨a1, a2⟩ ⟨a3, a4⟩ ⟨p1, p2.trans top⟩ ⟨p3, p4.trans top⟩ ⟨b1, b2⟩ ⟨b3, b4⟩
    ⟨q1, q2.trans top⟩ ⟨q3, q4.trans top⟩

/-- **Nobody has to count exactly**: if each of the five cuts is off by at most 2 cards, the deck is within 1/3.  Piles can grow to 54 cards. -/
theorem loose_third {n m a c a' c' : ℕ} (hn : 51 ≤ n ∧ n ≤ 100) (h : CutsOff 2 n m a c a' c') : Shuffles 54 n (1 / 3) (looseHalves m a c a' c') := by
  exact loose_shuffles le_rfl hn h ((miscounted_third hn h.miscount).2.trans (by norm_num))

/-- If each cut is off by at most 1 card, it is within 1/6. -/
theorem loose_sixth {n m a c a' c' : ℕ} (hn : 51 ≤ n ∧ n ≤ 100) (h : CutsOff 1 n m a c a' c') : Shuffles 54 n (1 / 6) (looseHalves m a c a' c') := by
  exact loose_shuffles one_le_two hn h ((miscounted_sixth hn h.miscount).2.trans (by norm_num))

/-- **For smaller decks 6 riffles are enough at first**: 6, 11 and 7 come within 1/10 for 51 to 66 cards. -/
theorem half_deck_tenth_small {n : ℕ} (hn : 51 ≤ n ∧ n ≤ 66) : Shuffles 50 n (1 / 10) (halves n 6 11 7) := by
  have same : ∀ n ≤ 66, 51 ≤ n → (halfDeck n 6 11 7).say [0] = (halves n 6 11 7).expand ∧ (halfDeck n 6 11 7).seats [0] = [0] ∧
      (halves n 6 11 7).Ok 50 [n] [n] := by decide +kernel
  obtain ⟨said, ends, ok⟩ := same n hn.2 hn.1
  obtain ⟨play, tv, -⟩ := HumanTime.short_tenth hn
  exact (shuffles_iff (by omega)).mpr ⟨ok, by rw [play.steps_tv (by omega) said ends]; exact tv.trans (by norm_num)⟩

/-- 6, 9 and 6 come within 1/3 for 51 to 72 cards. -/
theorem half_deck_third_small {n : ℕ} (hn : 51 ≤ n ∧ n ≤ 72) : Shuffles 50 n (1 / 3) (halves n 6 9 6) := by
  have same : ∀ n ≤ 72, 51 ≤ n → (halfDeck n 6 9 6).say [0] = (halves n 6 9 6).expand ∧ (halfDeck n 6 9 6).seats [0] = [0] ∧
      (halves n 6 9 6).Ok 50 [n] [n] := by decide +kernel
  obtain ⟨said, ends, ok⟩ := same n hn.2 hn.1
  obtain ⟨play, tv, -⟩ := HumanTime.short_third hn
  exact (shuffles_iff (by omega)).mpr ⟨ok, by rw [play.steps_tv (by omega) said ends]; exact tv.trans (by norm_num)⟩

/-- So `halves n 7 11 7` is not the shortest of its kind for these decks: the same cuts with fewer riffles do. -/
theorem half_deck_not_shortest {n : ℕ} (hn : 51 ≤ n ∧ n ≤ 66) :
    ∃ a b c, Shuffles 50 n (1 / 10) (halves n a b c) ∧ (halves n a b c).riffles < (halves n 7 11 7).riffles :=
  ⟨6, 11, 7, half_deck_tenth_small hn, by simp [halves, Steps.riffles]⟩

/-- For Commander the original passes can be shortened at both thresholds,
keeping exactly the same cuts and stacks. -/
theorem commander_shorter {n : ℕ} (hn : n = 99 ∨ n = 100) :
    Shuffles 50 n (1/10) (halves n 7 11 7 (right := 10)) ∧
    Shuffles 50 n (1/3) (halves n 7 9 6 (right := 8)) ∧
    (halves n 7 11 7 (right := 10)).riffles < (halves n 7 11 7).riffles ∧
    (halves n 7 9 6 (right := 8)).riffles < (halves n 7 9 6).riffles := by
  obtain ⟨play, tv, -⟩ := staggered_tenth hn
  obtain ⟨quick, loose, -⟩ := staggered_third hn
  refine ⟨(shuffles_iff (by omega)).mpr ⟨?_, ?_⟩, (shuffles_iff (by omega)).mpr ⟨?_, ?_⟩,
    by simp [halves, Steps.riffles], by simp [halves, Steps.riffles]⟩
  · rcases hn with rfl | rfl <;> decide +kernel
  · rw [play.steps_tv (by omega) (by rcases hn with rfl | rfl <;> decide +kernel)
      (by decide +kernel)]
    exact tv.trans (by norm_num)
  · rcases hn with rfl | rfl <;> decide +kernel
  · rw [quick.steps_tv (by omega) (by rcases hn with rfl | rfl <;> decide +kernel)
      (by decide +kernel)]
    exact loose.trans (by norm_num)

/-- Seven passes on A and six on B in the middle give 37 in all. -/
theorem commander_ordered {n : ℕ} (hn : n = 99 ∨ n = 100) :
    Shuffles 50 n (1/3) (halves n 5 7 7 (right := 6)) := by
  obtain ⟨play, tv, -⟩ := ordered_third hn
  refine (shuffles_iff (by omega)).mpr ⟨?_, ?_⟩
  · rcases hn with rfl | rfl <;> decide +kernel
  · rw [play.steps_tv (by omega) (by rcases hn with rfl | rfl <;> decide +kernel)
      (by decide +kernel)]
    exact tv.trans (by norm_num)

/-- At both Commander sizes, the same pass counts work on both piles. -/
theorem commander_packets {n : ℕ} (hn : n = 99 ∨ n = 100) :
    Shuffles 50 n (1/10) (halves n 5 9 7) ∧
    Shuffles 50 n (1/3) (halves n 5 7 7) := by
  obtain ⟨play, tv, -⟩ := damped_tenth hn
  obtain ⟨quick, loose, -⟩ := damped_third hn
  refine ⟨(shuffles_iff (by omega)).mpr ⟨?_, ?_⟩, (shuffles_iff (by omega)).mpr ⟨?_, ?_⟩⟩
  · rcases hn with rfl | rfl <;> decide +kernel
  · rw [play.steps_tv (by omega) (by rcases hn with rfl | rfl <;> decide +kernel)
      (by decide +kernel)]
    exact tv.trans (by norm_num)
  · rcases hn with rfl | rfl <;> decide +kernel
  · rw [quick.steps_tv (by omega) (by rcases hn with rfl | rfl <;> decide +kernel)
      (by decide +kernel)]
    exact loose.trans (by norm_num)

/-- **Five cuts are optimal** for a fixed routine with a 50-card limit.
The same two swaps attain the minimum throughout this range of tolerances. -/
theorem fewest_cuts {n : ℕ} (hn : n = 99 ∨ n = 100) {ε : ℝ}
    (lo : 1 / 10 ≤ ε) (hi : ε ≤ 381 / 1000) :
    IsLeast {k | ∃ st : Steps, Shuffles 50 n ε st ∧ st.cuts = k} 5 := by
  have good := (commander_packets hn).1
  refine ⟨⟨halves n 5 9 7, ⟨good.ok, fun E => (good.near E).trans lo⟩, rfl⟩, ?_⟩
  rintro k ⟨st, h, rfl⟩
  obtain ⟨as, r', play, tv, _, cuts⟩ := h.script (by omega)
  exact (play.five_cuts hn tv hi).trans_eq cuts

/-- Cost when the two middle batches need different pass counts. -/
theorem halves_cost_right (n a b c right : ℕ) (ρ x y m : ℚ) :
    (halves n a b c right).cost (constant ρ x y m) [n] =
      (2 * (a + c) + b + right) * ρ + 5 * x + 5 * y + 2 * m := by
  simp only [halves, Steps.cost, Step.cost, constant]
  ring

/-- What the routine costs at constant prices. -/
theorem halves_cost (n a b c : ℕ) (ρ x y m : ℚ) :
    (halves n a b c).cost (constant ρ x y m) [n] = 2 * (a + b + c) * ρ + 5 * x + 5 * y + 2 * m := by
  rw [halves_cost_right]; ring

/-- **At every price the routine for 99 or 100 cards takes at most 42/11 times as long as the fastest way**, if carrying a packet costs no more than a
cut and a stack. -/
theorem half_deck_factor {n : ℕ} (hn : n = 99 ∨ n = 100) {ρ x y m : ℚ} (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (cheap : m ≤ x + y) {st : Steps}
    (h : Shuffles 50 n (1 / 10) st) : (halves n 5 9 7).cost (constant ρ x y m) [n] ≤ 42 / 11 * st.cost (constant ρ x y m) [n] := by
  have least : 11 ≤ st.riffles ∧ 5 ≤ st.cuts := by
    obtain ⟨as, r', play, tv, passes, cuts⟩ := h.script (by omega)
    have tv : as.tv n 0 r' ≤ (1 / 3 : ℚ) := tv.trans (by norm_num)
    rw [← passes, ← cuts]
    rcases hn with rfl | rfl
    · exact needs_99 play tv
    · exact needs_100 play tv
  have a := mul_le_mul_of_nonneg_left (by exact_mod_cast least.1 : (11 : ℚ) ≤ st.riffles) hρ
  have b := mul_le_mul_of_nonneg_left (by exact_mod_cast least.2 : (5 : ℚ) ≤ st.cuts) (hm.trans cheap)
  have t := h.cost_ge (ρ := ρ) (x := x) (y := y) hm
  rw [halves_cost_right]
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
lemma thousand_third : TimeBetween 50 1000 (1 / 3) 953 6406 := .of_catalogue 24 239 (by decide) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma thousand_tenth : TimeBetween 50 1000 (1 / 10) 953 6904 := .of_catalogue 25 239 (by decide) (by decide +kernel)

/-- **The table in the README**, for hands of 50 cards. -/
theorem times :
    TimeBetween 50 52 (1 / 3) 23 56 ∧ TimeBetween 50 52 (1 / 10) 23 72 ∧
    TimeBetween 50 99 (1 / 3) 53 133 ∧ TimeBetween 50 99 (1 / 10) 53 148 ∧
    TimeBetween 50 100 (1 / 3) 53 133 ∧ TimeBetween 50 100 (1 / 10) 53 148 ∧
    TimeBetween 50 200 (1 / 3) 123 454 ∧ TimeBetween 50 200 (1 / 10) 123 511 ∧
    TimeBetween 50 500 (1 / 3) 404 1804 ∧ TimeBetween 50 500 (1 / 10) 404 2092 ∧
    TimeBetween 50 1000 (1 / 3) 953 6406 ∧ TimeBetween 50 1000 (1 / 10) 953 6904 :=
  ⟨.of_catalogue 0 6 (by decide) (by decide +kernel),
    .of_catalogue 1 6 (by decide) (by decide +kernel),
    .of_catalogue 4 14 (by decide) (by decide +kernel),
    .of_catalogue 5 14 (by decide) (by decide +kernel),
    .of_catalogue 8 14 (by decide) (by decide +kernel),
    .of_catalogue 9 14 (by decide) (by decide +kernel),
    .of_catalogue 12 31 (by decide) (by decide +kernel),
    .of_catalogue 13 31 (by decide) (by decide +kernel),
    .of_catalogue 16 101 (by decide) (by decide +kernel),
    .of_catalogue 17 101 (by decide) (by decide +kernel), thousand_third, thousand_tenth⟩

/-- **Whoever can riffle 99 or 100 cards at once** needs 33 seconds with eleven riffles, and nothing takes less than 22. -/
theorem times_whole_deck_support : TimeBetween 100 99 (1 / 10) 22 33 ∧ TimeBetween 100 100 (1 / 10) 22 33 := by
  refine ⟨⟨⟨[.riffle 0 11], (whole_deck ⟨by norm_num, by norm_num⟩ (by norm_num) prices).2.shuffles (by norm_num), by decide +kernel⟩, fun st h => ?_⟩,
    ⟨⟨[.riffle 0 11], (whole_deck ⟨by norm_num, by norm_num⟩ (by norm_num) prices).2.shuffles (by norm_num), by decide +kernel⟩, fun st h => ?_⟩⟩
  · refine (at_least (low := [(1, 11, 11), (1, 0, 6)]) 6 (by norm_num) le_rfl (List.forall_mem_cons.mpr
      ⟨known_riffles (by norm_num) (hundred_riffles (.inl rfl)).2, List.forall_mem_cons.mpr
        ⟨known_support 5 (by decide +kernel), List.forall_mem_nil _⟩⟩) (by decide +kernel)).steps
      (by norm_num) zero_le_one h
  · refine (at_least (low := [(1, 11, 11), (1, 0, 6)]) 6 (by norm_num) le_rfl (List.forall_mem_cons.mpr
      ⟨known_riffles (by norm_num) (hundred_riffles (.inr rfl)).2, List.forall_mem_cons.mpr
        ⟨known_support 5 (by decide +kernel), List.forall_mem_nil _⟩⟩) (by decide +kernel)).steps
      (by norm_num) zero_le_one h

/-- The earlier time interval follows from the stronger support bound. -/
theorem times_whole_deck : TimeBetween 100 99 (1 / 10) 19 33 ∧ TimeBetween 100 100 (1 / 10) 19 33 := by
  obtain ⟨a, b⟩ := times_whole_deck_support
  exact ⟨⟨a.1, fun st h => le_trans (by norm_num : (19 : ℚ) ≤ 22) (a.2 st h)⟩,
         ⟨b.1, fun st h => le_trans (by norm_num : (19 : ℚ) ≤ 22) (b.2 st h)⟩⟩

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
    st.cost prices [n] = secondsFor m 133 454 1804 6406 ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ (1 / 3 : ℚ) := by
  obtain ⟨-, -, -, -, h₁, -, h₂, -, h₃, -, h₄, -⟩ := times
  exact pile hm (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)

/-- ... and within 1/10. -/
theorem big_pile_tenth {m : ℕ} (hm : m ≤ 1000) : ∃ (n : ℕ) (st : Steps), m ≤ n ∧ st.Ok 50 [n] [n] ∧
    st.cost prices [n] = secondsFor m 148 511 2092 6904 ∧
      ∀ E : Set (List ℕ), |st.chance (List.range n) {l | l.filter (· < m) ∈ E} - fairChance m E| ≤ (1 / 10 : ℚ) := by
  obtain ⟨-, -, -, -, -, h₁, -, h₂, -, h₃, -, h₄⟩ := times
  exact pile hm (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast h₃) (by exact_mod_cast h₄)

end Shufflemath.MainResults
