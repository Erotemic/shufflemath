import Shufflemath.FiniteDeck.BiasedHistories
import Shufflemath.FiniteDeck.BiasedRankLaw

open Shufflemath
open Shufflemath.FiniteDeck

/-!
# Typed acceptance consumer — obligation O1: the sequential bridge

The O1 obligation requires that the multi-pass biased rank law equals the law of
an **independently specified** sequential process: at each pass, draw a fresh
position-label vector from the production one-pass biased label law
`biasedLabels`, and apply the **actual** stable-sort step to the current deck.

The earlier composition identity `biasedHistories_comp_pullLaw` was
*definitional* — both of its sides were the same history-product pushforward
`histPermOfFold ∘ histLaw` — so on its own it carried no sequential content and
could not distinguish the history-product construction from an iterated
physical process.

This consumer states the substantive bridge.  The left-hand side
`histSeqRankLaw` is the `FiniteKernel.apply` iteration of the per-pass rank
kernel `histRankStepKernel` (built from the production `biasedLabels`), starting
from the identity deck permutation; it is **not** a pushforward of any history
law.  The right-hand side `biasedMultiRankLaw` **is** the history-product
pushforward.  The equality therefore cannot be satisfied by definition: it is
exactly the bridge theorem `histSeqRankLaw_eq_map_histPermOfFold`, proved by
induction over the passes (fold recursion `histPermOfFold_split`, mass split
`histLawMass_split`, and the per-pass kernel fiber).

## Rank versus pull orientation

`histRankStepKernel` is specified in the **pull** orientation: a fresh label
vector is pulled back through the current deck permutation via
`BinaryStableSort.precompEquiv`.  `histRankStepKernel_eq_cardForm` shows this
equals the **card-label** orientation (a fresh card-indexed label vector applied
directly).  The two agree because, for a fixed current permutation, pulling the
newly sampled position-label vector back through it induces the same biased
product law as sampling card labels directly — the reindexing
`biasedLabels_map_precompEquiv`, via `biasedLabels_mass` and permutation
reindexing of the finite product.  This is the rank-versus-pull orientation
identity the bridge relies on.
-/

section Bridge

variable {a : Nat} (ha : 0 < a)

/-- **O1 bridge — the independently specified sequential law equals the
history-product law.**  `histSeqRankLaw` iterates the actual stable sorts with a
fresh biased label draw per pass (production one-pass law `biasedLabels`, via
`histRankStepKernel`); it equals the multi-pass history-product rank law
`biasedMultiRankLaw`.  The left-hand side is a kernel iteration, not a history
pushforward, so this is not a definitional identity. -/
theorem c_sequential_eq_history_product (pList : List (Fin a → Rat))
    (hp : ∀ p ∈ pList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) (N : Nat) (hn : 0 < N) :
    histSeqRankLaw N a ha hn pList.length (histLaws pList)
        (histLaws_nonneg pList hp) (histLaws_total pList hp)
      = biasedMultiRankLaw ha pList hp N hn := by
  rw [histSeqRankLaw_eq_map_histPermOfFold N a ha hn pList.length
    (histLaws pList) (histLaws_nonneg pList hp) (histLaws_total pList hp)]
  rfl

/-- **O1 bridge — rank versus pull orientation.**  The per-pass rank kernel in
the pull orientation (a fresh label vector pulled back through the current deck
permutation `σ`) equals the card-label orientation (a fresh card-indexed label
vector applied directly through the actual stable-sort step).  This is the
orientation identity the bridge relies on: pulling the newly sampled
position-label vector back through a fixed permutation preserves the biased
product law conditional on that permutation. -/
example (N : Nat) (hn : 0 < N) (p : Fin a → Rat)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_total : ∑ i, p i = 1)
    (σ : Equiv.Perm (Fin N)) :
    histRankStepKernel N a ha hn p hp_nonneg hp_total σ
      = (biasedLabels p ha hn hp_nonneg hp_total).map
        (fun u => histSortStepPerm N a u σ) :=
  histRankStepKernel_eq_cardForm N a ha hn p hp_nonneg hp_total σ

end Bridge

section FixtureControl

/-!
## Independently enumerated control

Fixture: `N = 3`, `a = 2`, per-pass label laws
`p₁ = (3/4, 1/4)` and `p₂ = (1/3, 2/3)`.

The independent enumeration control pins, all verified by kernel computation:

* the **pair-collision probability** `∏ₜ Σₐ pₜ(a)² =
  ((3/4)² + (1/4)²) · ((1/3)² + (2/3)²) = (5/8) · (5/9) = 25/72`;
* the **six deck masses in the independent lexicographic order**
  `7/18, 233/1728, 259/1728, 233/1728, 259/1728, 1/24` (they sum to `1`),
  computed through the computable deck mass `histDeckMass` (the deck-level
  masses route through the noncomputable fold permutation `histPermOfFold`,
  so a computable pointwise restatement is needed for evaluation;
  `histDeckMass_eq_mass_map` identifies it with the true pushforward mass);
* the **exact total variation** to the uniform law on `Equiv.Perm (Fin 3)`,
  `2/9`, as a theorem about the actual `Dist.tv` of `biasedMultiRankLaw`.

The union-bound TV estimate at this fixture is `min 1 (C(3,2) · 25/72) =
min 1 (75/72) = 1`, which is trivial; the exact TV `2/9` below is the
substantive comparison.

The lexicographic order is the **deck** order: a deck is a position ↦ card
table `d = σ⁻¹`, where `σ = histPermOfFold h` is the card ↦ position fold
permutation.  The pinned list runs the `σ`-tables
`id, (0,2,1), (1,0,2), (2,0,1), (1,2,0), (2,1,0)`, whose inverse deck tables
run lexicographically through `(0,1,2), (0,2,1), (1,0,2), (2,0,1), (1,2,0),
(2,1,0)`.
-/

/-- The fixture pass-law list: `p₁ = (3/4, 1/4)`, `p₂ = (1/3, 2/3)` on `Fin 2`. -/
def fixturePList : List (Fin 2 → Rat) := [![3/4, 1/4], ![1/3, 2/3]]

/-- **Fixture collision pin.**  The pair-collision product at the fixture is
exactly `25/72`, matching the independently enumerated pair-collision
probability. -/
theorem fixture_collision : biasedCollisionProd fixturePList = 25/72 := by
  native_decide

/-- The fixture pass laws are normalized and nonnegative (so the general bridge
and TV theorems apply to it). -/
theorem fixturePList_valid :
    ∀ p ∈ fixturePList, (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 := by
  intro p hp
  simp only [fixturePList, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · refine ⟨?_, ?_⟩ <;> native_decide
  · refine ⟨?_, ?_⟩ <;> native_decide

/-! ### The six permutations of `Fin 3`

Each is a computable `Equiv.mk` with explicit position tables, so the deck
masses evaluate by kernel computation. -/

/-- The identity permutation of `Fin 3`. -/
def fixtureId : Equiv.Perm (Fin 3) := Equiv.mk id id (fun _ => rfl) (fun _ => rfl)

/-- The transposition `(0 1)` of `Fin 3`. -/
def fixtureSwap01 : Equiv.Perm (Fin 3) :=
  Equiv.mk ![1, 0, 2] ![1, 0, 2] (by intro x; fin_cases x <;> rfl)
    (by intro x; fin_cases x <;> rfl)

/-- The transposition `(0 2)` of `Fin 3`. -/
def fixtureSwap02 : Equiv.Perm (Fin 3) :=
  Equiv.mk ![2, 1, 0] ![2, 1, 0] (by intro x; fin_cases x <;> rfl)
    (by intro x; fin_cases x <;> rfl)

/-- The transposition `(1 2)` of `Fin 3`. -/
def fixtureSwap12 : Equiv.Perm (Fin 3) :=
  Equiv.mk ![0, 2, 1] ![0, 2, 1] (by intro x; fin_cases x <;> rfl)
    (by intro x; fin_cases x <;> rfl)

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0` of `Fin 3`. -/
def fixtureCycle120 : Equiv.Perm (Fin 3) :=
  Equiv.mk ![1, 2, 0] ![2, 0, 1] (by intro x; fin_cases x <;> rfl)
    (by intro x; fin_cases x <;> rfl)

/-- The 3-cycle `0 ↦ 2 ↦ 1 ↦ 0` of `Fin 3`. -/
def fixtureCycle201 : Equiv.Perm (Fin 3) :=
  Equiv.mk ![2, 0, 1] ![1, 2, 0] (by intro x; fin_cases x <;> rfl)
    (by intro x; fin_cases x <;> rfl)

/-- The six permutations of `Fin 3` in the independent lexicographic **deck**
order: as card ↦ position tables `σ` they are
`id, (0,2,1), (1,0,2), (2,0,1), (1,2,0), (2,1,0)`, whose inverse deck tables
(position ↦ card) run lexicographically. -/
def fixturePermsLex : List (Equiv.Perm (Fin 3)) :=
  [fixtureId, fixtureSwap12, fixtureSwap01, fixtureCycle201, fixtureCycle120,
    fixtureSwap02]

/-- **Fixture deck-mass pin.**  The six deck masses at the fixture, in the
independent lexicographic deck order, are exactly
`7/18, 233/1728, 259/1728, 233/1728, 259/1728, 1/24` (summing to `1`),
matching the independently enumerated control.  `histDeckMass` is the
computable pointwise restatement of the pushforward mass
(`histDeckMass_eq_mass_map`), so this pins the true deck masses of
`biasedMultiRankLaw`. -/
theorem fixture_masses_lex :
    fixturePermsLex.map (fun π => histDeckMass 3 2 2 (histLaws fixturePList) π)
      = [7/18, 233/1728, 259/1728, 233/1728, 259/1728, 1/24] := by
  native_decide

/-- **Fixture TV pin.**  The exact total variation of the fixture multi-pass
rank law to the uniform law on `Equiv.Perm (Fin 3)` is `2/9`, matching the
independently enumerated control.  This is a statement about the actual
`Dist.tv` of `biasedMultiRankLaw`: the law's masses are rewritten to the
computable `histDeckMass` pointwise (`histDeckMass_eq_mass_map`) and the
uniform masses via `GSR.mass_uniformDist`, then the finite sum is evaluated by
kernel computation. -/
theorem fixture_tv_exact :
    Dist.tv (biasedMultiRankLaw (by decide) fixturePList fixturePList_valid 3
        (by decide))
      (GSR.uniformDist (Equiv.Perm (Fin 3))) = 2/9 := by
  show (1/2 : Rat) * ∑ x : Equiv.Perm (Fin 3),
      |Dist.mass (biasedMultiRankLaw (by decide) fixturePList fixturePList_valid
          3 (by decide)) x
        - Dist.mass (GSR.uniformDist (Equiv.Perm (Fin 3))) x| = 2/9
  have hmass : ∀ x : Equiv.Perm (Fin 3),
      Dist.mass (biasedMultiRankLaw (by decide) fixturePList fixturePList_valid
          3 (by decide)) x
        = histDeckMass 3 2 2 (histLaws fixturePList) x := by
    intro x
    show Dist.mass ((histLaw (histLaws fixturePList)
        (histLaws_nonneg fixturePList fixturePList_valid)
        (histLaws_total fixturePList fixturePList_valid)).map histPermOfFold) x
      = histDeckMass 3 2 2 (histLaws fixturePList) x
    exact (histDeckMass_eq_mass_map 3 2 2 (histLaws fixturePList)
      (histLaws_nonneg fixturePList fixturePList_valid)
      (histLaws_total fixturePList fixturePList_valid) x).symm
  simp only [hmass, GSR.mass_uniformDist]
  native_decide

end FixtureControl