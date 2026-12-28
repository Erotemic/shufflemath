module

public import Shufflemath.HumanTime.FiftyTwo
public import Shufflemath.HumanTime.HalfDeck
public import Shufflemath.HumanTime.DampedSwaps
public import Shufflemath.HumanTime.FourPiles
public import Shufflemath.HumanTime.FiveHundred
public import Shufflemath.HumanTime.FiveHundredThree
public import Shufflemath.HumanTime.Thousand

@[expose] public section

/-!
# The catalogue of proved plans

`catalogue` lists the headline decks with a plan and with what every plan needs; `catalogue_good` is about every entry.
`dev/human_shuffle_planner/export_catalogue.lean` writes out this very list, and unless asked for unproved plans the planner prints nothing else.
`Answer.lean` checks each printed answer against it.

No prices occur, except in `sized`.  A plan is a list of actions, so any prices of actions give its time (`Script.time`); a lower bound
is a list of `(a, b, w)`: `a` times the passes and `b` times the cuts are at least `w`.  There are as many stacks as cuts
(`Script.Plays.stacks_eq`), so these bound the time at all constant prices.
-/

namespace Shufflemath.HumanTime

structure Entry where
  cards : ℕ
  /-- Most cards in one riffle. -/
  cap : ℕ
  /-- Allowed distance from uniform. -/
  ε : ℚ
  /-- One slot less than there are. -/
  slots : ℕ
  plan : Script (Fin (slots + 1))
  low : List (ℕ × ℕ × ℕ)
  /-- Least seconds at the prices `sizeDependent`, where proved. -/
  sized : Option ℚ := none

/-- What is proved of an entry: its plan is legal and close enough, and every such plan needs that much. -/
structure Entry.Good (e : Entry) : Prop where
  plays : e.plan.Plays e.cap e.cards 0 0
  close : e.plan.tv e.cards 0 0 ≤ e.ε
  needs : ∀ (ι : Type) [LinearOrder ι] [Fintype ι] (bs : Script ι) (r r' : ι), bs.Plays e.cap e.cards r r' → bs.tv e.cards r r' ≤ e.ε →
    (∀ x ∈ e.low, x.2.2 ≤ x.1 * bs.total Action.passCount (newView e.cards r) + x.2.1 * bs.total Action.cutCount (newView e.cards r)) ∧
      ∀ t ∈ e.sized, t ≤ bs.time sizeDependent e.cards r

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {as : Script ι} {r r' : ι}

theorem counts_503 (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 1000 : ℚ)) :
    49 ≤ as.total Action.cutCount (newView 503 r) ∧ 4482 < 46 *
      as.total Action.passCount (newView 503 r) + 10 * as.total Action.cutCount (newView 503 r) :=
  h.counts hε (by norm_num) (c₀ := 48) (h.stacks_eq (by norm_num) ▸
    allocation_503 h (hε.trans (Rat.cast_le.mpr (by norm_num)))) 8 4482 [502, 302, 170, 94, 52, 31, 20, 14, 11] (by decide +kernel)

theorem counts_503' (h : as.Plays 47 503 r r') (hε : as.tv 503 r r' ≤ (1 / 100 : ℚ)) :
    49 ≤ as.total Action.cutCount (newView 503 r) ∧ 4300 < 46 *
      as.total Action.passCount (newView 503 r) + 10 * as.total Action.cutCount (newView 503 r) :=
  h.counts hε (by norm_num) (c₀ := 48) (h.stacks_eq (by norm_num) ▸
    allocation_503 h (hε.trans (Rat.cast_le.mpr (by norm_num)))) 8 4300 [502, 299, 167, 90, 49, 27, 16, 11, 8] (by decide +kernel)

end

def catalogue : List Entry := [
  ⟨52, 50, 1 / 3, _, by_degree_third_plan, [(1, 0, 5), (0, 1, 2)], none⟩,
  ⟨52, 50, 1 / 10, _, by_degree_tenth_plan, [(1, 0, 5), (0, 1, 2)], none⟩,
  ⟨52, 50, 1 / 100, _, by_degree_hundredth_plan, [(0, 1, 3), (49, 7, 279)], none⟩,
  ⟨52, 50, 1 / 1000, _, by_degree_thousandth_plan, [(0, 1, 3), (49, 7, 279)], none⟩,
  ⟨99, 50, 1 / 3, _, fiveSeven (7,6), [(1, 0, 11), (0, 1, 5)], none⟩,
  ⟨99, 50, 1 / 10, _, packetSwaps 9 7, [(1, 0, 11), (0, 1, 5)], none⟩,
  ⟨99, 50, 1 / 100, _, ninety_nine_hundredth_plan, [(0, 1, 5), (49, 8, 625)], none⟩,
  ⟨99, 50, 1 / 1000, _, ninety_nine_thousandth_plan, [(0, 1, 5), (49, 8, 650)], none⟩,
  ⟨100, 50, 1 / 3, _, fiveSeven (7,6), [(1, 0, 11), (0, 1, 5)], none⟩,
  ⟨100, 50, 1 / 10, _, packetSwaps 9 7, [(1, 0, 11), (0, 1, 5)], none⟩,
  ⟨100, 50, 1 / 100, _, hundred_hundredth_plan, [(0, 1, 5), (49, 8, 632)], none⟩,
  ⟨100, 50, 1 / 1000, _, hundred_thousandth_plan, [(0, 1, 5), (49, 8, 658)], none⟩,
  ⟨200, 50, 1 / 3, _, FourPiles.third_plan, [(1, 0, 25), (0, 1, 12)], none⟩,
  ⟨200, 50, 1 / 10, _, FourPiles.tenth_plan, [(1, 0, 25), (0, 1, 12)], none⟩,
  ⟨200, 50, 1 / 100, _, FourPiles.hundredth_plan, [(0, 1, 12), (49, 9, 1461)], none⟩,
  ⟨200, 50, 1 / 1000, _, FourPiles.thousandth_plan, [(0, 1, 12), (49, 9, 1524)], none⟩,
  ⟨500, 50, 1 / 3, _, FiveHundred.third_plan, [(1, 0, 76), (0, 1, 44)], none⟩,
  ⟨500, 50, 1 / 10, _, FiveHundred.tenth_plan, [(1, 0, 76), (0, 1, 44)], none⟩,
  ⟨500, 50, 1 / 100, _, FiveHundred.hundredth_plan, [(0, 1, 44), (49, 10, 4272)], none⟩,
  ⟨500, 50, 1 / 1000, _, FiveHundred.thousandth_plan, [(0, 1, 44), (49, 10, 4453)], none⟩,
  ⟨503, 47, 1 / 3, _, FiveHundredThree.third_plan, [(1, 0, 81), (0, 1, 49)], some 618.88⟩,
  ⟨503, 47, 1 / 10, _, FiveHundredThree.tenth_plan, [(1, 0, 81), (0, 1, 49)], some 619⟩,
  ⟨503, 47, 1 / 100, _, FiveHundredThree.hundredth_plan, [(0, 1, 49), (46, 10, 4301)], some 630.99⟩,
  ⟨503, 47, 1 / 1000, _, FiveHundredThree.thousandth_plan, [(0, 1, 49), (46, 10, 4483)], some 653.54⟩,
  ⟨1000, 50, 1 / 3, _, Thousand.third_plan, [(1, 0, 171), (0, 1, 110)], none⟩,
  ⟨1000, 50, 1 / 10, _, Thousand.tenth_plan, [(1, 0, 171), (0, 1, 110)], none⟩,
  ⟨1000, 50, 1 / 100, _, Thousand.hundredth_plan, [(1, 0, 171), (0, 1, 110)], none⟩,
  ⟨1000, 50, 1 / 1000, _, Thousand.thousandth_plan, [(0, 1, 110), (49, 11, 9910)], none⟩,
  -- The two piles at 99 cards can have different per-pass prices.
  ⟨99, 50, 1 / 3, _, fiveSeven (6,7), [(1, 0, 11), (0, 1, 5)], none⟩]

/-- **Every plan and every lower bound of the catalogue is proved.** -/
theorem catalogue_good : ∀ e ∈ catalogue, e.Good := by
  have two : ∀ {P C a b c d w : ℕ}, c ≤ C ∧ w < a * P + b * C → d = w + 1 →
      ∀ x ∈ [(0, 1, c), (a, b, d)], x.2.2 ≤ x.1 * P + x.2.1 * C := by
    rintro P C a b c d w ⟨h, h'⟩ rfl x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  have both : ∀ {P C p c : ℕ}, p ≤ P ∧ c ≤ C → ∀ x ∈ [(1, 0, p), (0, 1, c)], x.2.2 ≤ x.1 * P + x.2.1 * C := by
    rintro P C p c ⟨h, h'⟩ x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp only <;> omega
  have no : ∀ {q : ℚ}, ∀ t ∈ (none : Option ℚ), t ≤ q := by simp
  have one : ∀ {q s : ℚ}, s ≤ q → ∀ t ∈ some s, t ≤ q := by rintro q s h t ⟨⟩; exact h
  simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨by_degree_third_reached.1, by_degree_third_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_52 h hε), no⟩⟩,
    ⟨by_degree_tenth_reached.1, by_degree_tenth_reached.2.1, fun _ _ _ _ _ _ h hε =>
      ⟨both (needs_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))), no⟩⟩,
    ⟨by_degree_hundredth_reached.1, by_degree_hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_52 h hε) rfl, no⟩⟩,
    ⟨by_degree_thousandth_reached.1, by_degree_thousandth_reached.2.1, fun _ _ _ _ _ _ h hε =>
      ⟨two (counts_52 h (hε.trans (Rat.cast_le.mpr (by norm_num)))) rfl, no⟩⟩,
    ⟨(ordered_third (N := 99) (by norm_num)).1, (ordered_third (N := 99) (by norm_num)).2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_99 h hε), no⟩⟩,
    ⟨(damped_tenth (N := 99) (by norm_num)).1, (damped_tenth (N := 99) (by norm_num)).2.1, fun _ _ _ _ _ _ h hε =>
      ⟨both (needs_99 h (hε.trans (Rat.cast_le.mpr (by norm_num)))), no⟩⟩,
    ⟨ninety_nine_hundredth_reached.1, ninety_nine_hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_99' h hε) rfl, no⟩⟩,
    ⟨ninety_nine_thousandth_reached.1, ninety_nine_thousandth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_99 h hε) rfl, no⟩⟩,
    ⟨(ordered_third (N := 100) (by norm_num)).1, (ordered_third (N := 100) (by norm_num)).2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_100 h hε), no⟩⟩,
    ⟨(damped_tenth (N := 100) (by norm_num)).1, (damped_tenth (N := 100) (by norm_num)).2.1, fun _ _ _ _ _ _ h hε =>
      ⟨both (needs_100 h (hε.trans (Rat.cast_le.mpr (by norm_num)))), no⟩⟩,
    ⟨hundred_hundredth_reached.1, hundred_hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_100' h hε) rfl, no⟩⟩,
    ⟨hundred_thousandth_reached.1, hundred_thousandth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_100 h hε) rfl, no⟩⟩,
    ⟨FourPiles.third_reached.1, FourPiles.third_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_third_200 h hε), no⟩⟩,
    ⟨FourPiles.tenth_reached.1, FourPiles.tenth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_tenth_200 h hε), no⟩⟩,
    ⟨FourPiles.hundredth_reached.1, FourPiles.hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_200' h hε) rfl, no⟩⟩,
    ⟨FourPiles.thousandth_reached.1, FourPiles.thousandth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_200 h hε) rfl, no⟩⟩,
    ⟨FiveHundred.third_reached.1, FiveHundred.third_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_third_500 h hε), no⟩⟩,
    ⟨FiveHundred.tenth_reached.1, FiveHundred.tenth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_tenth_500 h hε), no⟩⟩,
    ⟨FiveHundred.hundredth_reached.1, FiveHundred.hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_500' h hε) rfl, no⟩⟩,
    ⟨FiveHundred.thousandth_reached.1, FiveHundred.thousandth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_500 h hε) rfl, no⟩⟩,
    ⟨FiveHundredThree.third_reached.1, FiveHundredThree.third_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_third_503 h hε), one (time_ge_third_503 h hε)⟩⟩,
    ⟨FiveHundredThree.tenth_reached.1, FiveHundredThree.tenth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_tenth_503 h hε), one (time_ge_tenth_503 h hε)⟩⟩,
    ⟨FiveHundredThree.hundredth_reached.1, FiveHundredThree.hundredth_reached.2.1, fun _ _ _ _ _ _ h hε =>
      ⟨two (counts_503' h hε) rfl, one (time_ge_503' h hε)⟩⟩,
    ⟨FiveHundredThree.thousandth_reached.1, FiveHundredThree.thousandth_reached.2.1, fun _ _ _ _ _ _ h hε =>
      ⟨two (counts_503 h hε) rfl, one (time_ge_503 h hε)⟩⟩,
    ⟨Thousand.third_reached.1, Thousand.third_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_third_1000 h hε), no⟩⟩,
    ⟨Thousand.tenth_reached.1, Thousand.tenth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_tenth_1000 h hε), no⟩⟩,
    ⟨Thousand.hundredth_reached.1, Thousand.hundredth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_1000' h hε), no⟩⟩,
    ⟨Thousand.thousandth_reached.1, Thousand.thousandth_reached.2.1, fun _ _ _ _ _ _ h hε => ⟨two (counts_1000 h hε) rfl, no⟩⟩,
    ⟨(ordered_third_flip (N := 99) (by norm_num)).1, (ordered_third_flip (N := 99) (by norm_num)).2.1, fun _ _ _ _ _ _ h hε => ⟨both (needs_99 h hε), no⟩⟩⟩

end Shufflemath.HumanTime
