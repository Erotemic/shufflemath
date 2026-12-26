module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose]
public section

namespace Shufflemath
namespace FiniteDeck

/-!
# Pile histograms (B3 lumping)

This module defines the lumped histogram: given a `k`-pile allocation
`cardPile : Fin k → Finset (Fin N)` and a category map `color : Fin N → Fin c`,
`lump` counts how many cards of category `j` sit in pile `i`.  It then proves
the row-total fact: summing the `j`-counts over all categories recovers the
pile's card count (the color filters partition a pile).

This is the reusable arbitrary-finite-deck core that B4 (multi-pile exchange)
and T5 (within-pile orbit) build on.  It generalizes `Fiber.lean`'s
`swapFiber` (k = 2, categories = the two piles).

## Note on this Mathlib's `Finset` API

The classic spellings `Finset.count` and `Finset.PairwiseDisjoint` are not
available in this Mathlib version: `count` has been refactored away (use
`filter … |>.card`) and `PairwiseDisjoint` lives at the `Set` level
(coerce a `Finset` with `(s : Set ι)`).  This file is written against that
API, mirroring the `fiberDisjoint` / `fiberCard` / `Finset.card_biUnion`
idiom already in `FiniteDeck/Fiber.lean`.

### Column total

`lump_categoryTotal` — summing the `i`-counts over all piles equals the deck's
category-`j` count — additionally needs the piles to be **pairwise disjoint**
(a valid allocation); with a `hPiles : ∀ i j, i ≠ j → Disjoint (cardPile i)
(cardPile j)` hypothesis it goes through by `Finset.card_biUnion` on the
filtered piles plus `Finset.filter_biUnion`.  Proved below.
-/

/-- The lumped count of category-`j` cards inside pile `i`.
    Uses `filter … |>.card` (this Mathlib has no `Finset.count`). -/
def lump (cardPile : Fin k → Finset (Fin N)) (color : Fin N → Fin c)
    (i : Fin k) (j : Fin c) : ℕ :=
  (cardPile i).filter (fun x => color x = j) |>.card

/-- Row-sum: summing the `j`-counts over all categories gives the pile's
    total card count.  The color filters of a fixed pile partition that pile
    (every card has exactly one color), so their disjoint union is the pile. -/
theorem lump_pileTotal (cardPile : Fin k → Finset (Fin N)) (color : Fin N → Fin c)
    (i : Fin k) :
    (Finset.univ : Finset (Fin c)).sum (fun j => lump cardPile color i j) =
      (cardPile i).card := by
  let hf (j : Fin c) := (cardPile i).filter (fun x : Fin N => color x = j)
  -- Unfold `lump` to the `hf`-indexed card counts.
  have hLump : (Finset.univ : Finset (Fin c)).sum (fun j => lump cardPile color i j) =
      (Finset.univ : Finset (Fin c)).sum (fun j => (hf j).card) := by
    simp only [lump, hf]
  rw [hLump]
  -- Disjointness: two different color filters of the same pile share no card
  -- (a card has one color).  Mirrors `FiniteDeck.Fiber.fiberDisjoint`.
  have hDisj : ((Finset.univ : Finset (Fin c)) : Set (Fin c)).PairwiseDisjoint hf := by
    intros a _ b _ hne
    change Disjoint (hf a) (hf b)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    subst y
    simp only [hf, Finset.mem_filter] at hx hy
    exact hne (hx.2.symm.trans hy.2)
  -- Cover: the color filters of the pile union to the pile itself.
  have hCover : ((Finset.univ : Finset (Fin c)).biUnion hf) = (cardPile i) := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hf, Finset.mem_filter]
    by_cases hxc : x ∈ cardPile i
    · constructor
      · rintro ⟨_, ⟨hxc', _⟩⟩; exact hxc'
      · intro _; exact ⟨color x, ⟨hxc, rfl⟩⟩
    · constructor
      · rintro ⟨_, ⟨hxc', _⟩⟩; exact hxc'
      · intro h; exact (hxc h).elim
  calc (Finset.univ : Finset (Fin c)).sum (fun j => (hf j).card)
      = (((Finset.univ : Finset (Fin c)).biUnion hf)).card := (Finset.card_biUnion hDisj).symm
    _ = (cardPile i).card := congrArg Finset.card hCover

/-- Column-sum: summing the `i`-counts over all piles equals the number of
    category-`j` cards in the union of the piles.  The piles are assumed
    pairwise disjoint (a valid allocation); disjoint piles make the filtered
    (category-`j`) sub-piles disjoint, so their `card`s sum to the `card` of
    their `biUnion`, which (by `Finset.filter_biUnion`) is the filter of the
    piles' `biUnion`.  When the piles partition the whole deck, the right side
    is the deck's category-`j` count. -/
theorem lump_categoryTotal
    (cardPile : Fin k → Finset (Fin N)) (color : Fin N → Fin c)
    (hPiles : ∀ i j, i ≠ j → Disjoint (cardPile i) (cardPile j))
    (j : Fin c) :
    (Finset.univ : Finset (Fin k)).sum (fun i => lump cardPile color i j) =
      (((Finset.univ : Finset (Fin k)).biUnion cardPile).filter (fun x => color x = j)).card := by
  let p (x : Fin N) : Prop := color x = j
  let hf (i : Fin k) := (cardPile i).filter p
  -- Unfold `lump` to the filtered sub-pile card counts.
  have hLump : (Finset.univ : Finset (Fin k)).sum (fun i => lump cardPile color i j) =
      (Finset.univ : Finset (Fin k)).sum (fun i => (hf i).card) := by
    simp only [lump, hf, p]
  -- The filtered sub-piles are disjoint: a card common to two of them would be
  -- in two disjoint piles.  Mirrors the disjointness step of `lump_pileTotal`.
  have hDisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint hf := by
    intros a _ b _ hne
    change Disjoint (hf a) (hf b)
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy hxy
    simp only [hf, p, Finset.mem_filter] at hx hy
    have hPD := Finset.disjoint_iff_ne.mp (hPiles a b hne)
    exact (hPD x hx.1 y hy.1) hxy
  -- Sum the disjoint sub-pile cards to the `biUnion`'s card, then commute the
  -- `filter` across the `biUnion`.
  calc (Finset.univ : Finset (Fin k)).sum (fun i => (hf i).card)
      = (((Finset.univ : Finset (Fin k)).biUnion hf)).card := (Finset.card_biUnion hDisj).symm
    _ = (((Finset.univ : Finset (Fin k)).biUnion cardPile).filter p).card := by
        simp only [Finset.filter_biUnion, hf, p]

/- T5 numerator: the per-category binomial.

The histogram-level T5 exchange probability (see the roadmap T5 section) has
numerator `∏_c binom(X_{i,c}, a_c) · binom(X_{j,c}, b_c)` and denominator
`binom(n_i, k) · binom(n_j, k)`.  This section proves the per-category atom:
the number of ways to choose exactly `a_c` cards from the `X_c` cards of
category `c` is the binomial coefficient `choose (X c) (a c)`, the single-factor
building block of the numerator.  The product over categories and the two-pile
product are the next assembly steps (see the G5/T5 state note). -/

/-- The number of ways to choose exactly `a i` cards from the `X i` cards of
    category `i`: the cardinality of the `a_i`-subsets of the `X_i`-card category. -/
def allocCard (c : ℕ) (X a : Fin c → ℕ) (i : Fin c) : ℕ :=
  (Finset.powersetCard (a i) (Finset.univ : Finset (Fin (X i)))).card

/-- The per-category numerator factor of the T5 histogram exchange: choosing
    `a_i` of the `X_i` cards of category `i` is counted by `choose (X i) (a i)`. -/
theorem allocCard_choose (c : ℕ) (X a : Fin c → ℕ) (i : Fin c) :
    allocCard c X a i = Nat.choose (X i) (a i) := by
  unfold allocCard
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The per-category fiber: the `a_j`-subsets of the `X_j`-card category `j`.
    (Declared as its concrete `Finset` type so it can be used with `Finset.pi`.) -/
def catAlloc (c : ℕ) (X a : Fin c → ℕ) (j : Fin c) : Finset (Finset (Fin (X j))) :=
  Finset.powersetCard (a j) (Finset.univ : Finset (Fin (X j)))

/- **Product-over-categories numerator.**  The number of full category-allocations
   of one pile — choose `a_j` cards of each category `j` from its `X_j` cards, for
   every `j` — is the product of the per-category binomials `∏_c C(X_c, a_c)`, the
   per-pile factor of the T5 histogram numerator.  Proved via `Finset.card_pi`, a
   pure `Finset.card` computation, which **bypasses the Fintype-of-`Π` sub-wall**
   (a `Fintype` instance of the product `Π j, catAlloc … j` does not synthesize at
   statement level; see the G5 state doc, Wall 2).  Composes with `allocCard_choose`
   (per-category) and the follow-up-4 denominator (`histAllocSum_choose`) toward the
   full T5 transition `Pr(a,b|X)`. -/
theorem allocPi_card (c : ℕ) (X a : Fin c → ℕ) :
    ((Finset.univ : Finset (Fin c)).pi (fun j => catAlloc c X a j)).card =
      (Finset.univ : Finset (Fin c)).prod (fun j => Nat.choose (X j) (a j)) := by
  classical
  rw [Finset.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  dsimp [catAlloc]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## The per-pile lumped numerator, as a standalone function

The per-pile factor of the T5 histogram transition — the number of full
category-level selections of `a_j` cards from the `X_j` cards of each category
`j` — is `allocPi_card`'s right-hand side.  This section spells it as an explicit
standalone `def`, so the two-pile T5 kernel can be written as a product of per-pile
weights without restating the product form. -/

/-- The **per-pile lumped numerator** as a standalone function: the number of
    category-level selections of `a_j` cards from the `X_j` cards of each
    category `j`, product over all categories.  This is exactly the
    right-hand side of `allocPi_card`, spelled as its own `def`. -/
def lumpedNum (c : ℕ) (X a : Fin c → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin c)).prod fun j => Nat.choose (X j) (a j)

/-- The per-pile lumped numerator agrees with `allocPi_card`'s right-hand side:
    the allocation-level counting identity (a `Finset.card` computation) and the
    explicit weight form agree. -/
theorem lumpedNum_eq_allocPi_card_rhs (c : ℕ) (X a : Fin c → ℕ) :
    lumpedNum c X a = (Finset.univ : Finset (Fin c)).prod fun j => Nat.choose (X j) (a j) := rfl

/-! ## The two-pile joint numerator factors as the product of per-pile weights

This is the Fubini-style factorization that makes the two-pile T5 kernel a product of
two per-pile weights — the mathematical key step from the counting core
(`allocPi_card`) toward the lumped kernel-equality headline (`G5capstone`). -/

/-- The **two-pile joint numerator** factors as the product of the per-pile lumped
    numerators: the `(a, b)`-allocation count across two piles with per-category
    counts `X` and `Y` is the product of the separate per-pile allocation counts. -/
theorem twoPile_lumpedNum_factor (c : ℕ) (X a Y b : Fin c → ℕ) :
    lumpedNum c X a * lumpedNum c Y b =
      (Finset.univ : Finset (Fin c)).prod fun j =>
        (Nat.choose (X j) (a j) * Nat.choose (Y j) (b j)) := by
  rw [lumpedNum, lumpedNum, ← Finset.prod_mul_distrib]

/-! ## The normalized two-pile lumped transition (the T5 kernel shape)

The T5 kernel's two-pile per-pile factors are **conditional masses**: the
probability that a `k`-card choice from a pile (whose per-category counts are
`X`) lands on the category-breakdown `a`.  Normalizing the per-pile numerator
by the universal denominator `choose (ΣX) k` gives the per-pile conditional
mass; the two piles are chosen independently, so the lumped two-pile
transition is the product of the two conditional masses. -/

/-- The **per-pile conditional lumped mass** for a fixed category-allocation
`a`: the number of category-level selections of `a_j` cards from the pile's
`X_j` cards of category `j`, normalized by the total number of ways to choose
`k` cards from the pile.  This is the multivariate-hypergeometric conditional
mass of the per-pile factor of the T5 histogram transition. -/
def lumpedConditionalMass (c : ℕ) (X a : Fin c → ℕ) (k : ℕ) : Rat :=
  (lumpedNum c X a : Rat) / (Nat.choose (Finset.univ.sum X) k : Rat)

/-- The **two-pile lumped transition** for a fixed `(a, b)` pair: the product
of the per-pile lumped numenators, normalized by the universal denominator
`choose (ΣX) k * choose (ΣY) k` — the T5 histogram-level transition kernel. -/
def lumpedTransition (c : ℕ) (X Y : Fin c → ℕ) (k : ℕ) (a b : Fin c → ℕ) : Rat :=
  (lumpedNum c X a * lumpedNum c Y b : Rat) /
    ((Nat.choose (Finset.univ.sum X) k * Nat.choose (Finset.univ.sum Y) k : Nat) : Rat)

/-- The two-pile lumped transition factors as the product of the two per-pile
conditional masses: the two piles' allocations are chosen independently, and
the lumped kernel is the product of the two per-pile conditional masses.  This
is the mathematical shape of the T5 transition — the key factorization from
the counting core toward the `G5capstone` kernel-equality headline. -/
theorem lumpedTransition_factors (c : ℕ) (X Y : Fin c → ℕ) (k : ℕ) (a b : Fin c → ℕ)
    (hX : (Nat.choose (Finset.univ.sum X) k : Rat) ≠ 0)
    (hY : (Nat.choose (Finset.univ.sum Y) k : Rat) ≠ 0) :
    lumpedTransition c X Y k a b =
      lumpedConditionalMass c X a k * lumpedConditionalMass c Y b k := by
  simp only [lumpedTransition, lumpedConditionalMass]
  field_simp [hX, hY]
  push_cast
  ring


/-! ## The per-category factorial rewrite at arbitrary `c` (the detailed-balance core)

The algebraic core of the general-`c` stationary law (`πK = π` for the lumped
two-pile kernel): the factorization of the per-category joint numerator —
`choose (r_j) (X_j) * choose (X_j) (a_j) * choose (r_j - X_j) (b_j)` — equal to
the post-exchange per-category weight — `choose (r_j) (X_j - a_j + b_j) * choose (X_j - a_j + b_j) (b_j) * choose (r_j - (X_j - a_j + b_j)) (a_j)` — is the
"0-cat" rewrite that the two-pile/two-color stationary proof uses in
`HistogramFiber.lean` (`choose_rewrite_zero_cat`).  This module lifts the
identity to the **product over categories** (`∏_c`), so the general-`c`
detailed balance can be reduced to a per-category application instead of a
fresh global argument.  The proof is the same factorial-cancellation argument
— both sides multiply by the same denominator to `r_j.factorial` — and it is
self-contained here (identical to the two-pile lemma's proof) rather than an
import from `HistogramFiber.lean`, which would drag the whole BL surface into
this leaf module. -/

/-- The per-category rewrite identity (the two-pile form, here reusable as a
    self-contained private fact for the product lift below): for a single
    category with total `r`, left-pile per-category count `X`, removed
    `a`, added `b`, and a fully-valid exchange (`a ≤ X`, `b ≤ r - X`,
    `X ≤ r`), the per-category joint numerator `choose r X * choose X a *
    choose (r - X) b` equals the post-exchange per-category weight
    `choose r (X - a + b) * choose (X - a + b) b * choose (r - (X - a + b)) a`. -/
private theorem choose_rewrite_zero_cat_all (r X a b : ℕ)
    (ha : a ≤ X) (hb : b ≤ r - X) (hXr0 : X ≤ r) :
    Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b =
      Nat.choose r (X - a + b) * Nat.choose (X - a + b) b * Nat.choose (r - (X - a + b)) a := by
  have hYle : X - a + b ≤ r := by omega
  have hYA : b ≤ X - a + b := by omega
  have hRYa : a ≤ r - (X - a + b) := by omega
  have hDpos : a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial ≠ 0 := by
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero
      (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero (X - a)))
      (Nat.factorial_ne_zero b)) (Nat.factorial_ne_zero (r - X - b))
  have hL : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) = r.factorial := by
    have hassoc : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
        (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
        Nat.choose r X * (Nat.choose X a * a.factorial * (X - a).factorial) *
          (Nat.choose (r - X) b * b.factorial * (r - X - b).factorial) := by ring
    rw [hassoc, Nat.choose_mul_factorial_mul_factorial ha, Nat.choose_mul_factorial_mul_factorial hb]
    exact Nat.choose_mul_factorial_mul_factorial hXr0
  have hR : (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b *
        Nat.choose (r - (X - a + b)) a) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) = r.factorial := by
    have h4 : Nat.choose (X - a + b) b * b.factorial * ((X - a + b) - b).factorial = (X - a + b).factorial :=
      Nat.choose_mul_factorial_mul_factorial hYA
    have h5 : Nat.choose (r - (X - a + b)) a * a.factorial * ((r - (X - a + b)) - a).factorial = (r - (X - a + b)).factorial :=
      Nat.choose_mul_factorial_mul_factorial hRYa
    have h6 : Nat.choose r (X - a + b) * (X - a + b).factorial * (r - (X - a + b)).factorial = r.factorial :=
      Nat.choose_mul_factorial_mul_factorial hYle
    have e1' : X - a = (X - a + b) - b := by omega
    have e2' : r - X - b = r - (X - a + b) - a := by omega
    have hassoc : (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b *
        Nat.choose (r - (X - a + b)) a) *
        (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
        Nat.choose r (X - a + b) * (Nat.choose (X - a + b) b * b.factorial * ((X - a + b) - b).factorial) *
          (Nat.choose (r - (X - a + b)) a * a.factorial * ((r - (X - a + b)) - a).factorial) := by
      rw [show (X - a).factorial = ((X - a + b) - b).factorial from congrArg Nat.factorial e1',
          show (r - X - b).factorial = (r - (X - a + b) - a).factorial from congrArg Nat.factorial e2']
      ring
    rw [hassoc, h4, h5]
    exact h6
  have hstep : (Nat.choose r X * Nat.choose X a * Nat.choose (r - X) b) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) =
      (Nat.choose r (X - a + b) * Nat.choose (X - a + b) b * Nat.choose (r - (X - a + b)) a) *
      (a.factorial * (X - a).factorial * b.factorial * (r - X - b).factorial) := by
    rw [hL, hR]
  exact mul_right_cancel₀ hDpos hstep

/-- **The per-category rewrite, lifted to the product over the `c` categories.**
    For a valid exchange (per-category `a_j ≤ X_j`, `b_j ≤ r_j - X_j`,
    `X_j ≤ r_j`), the joint two-pile per-category numerator factorizes through
    the exchanged histogram `Y_j = X_j - a_j + b_j` as `∏_j choose (r_j) (Y_j) * choose (Y_j) (b_j) * choose (r_j - Y_j) (a_j)`.
    This is the detailed-balance identity the general-`c` `πK = π` proof
    needs — the one algebraic step in the `∑_{a,b}` re-indexing that
    rewrites the pre-exchange numerator into the post-exchange one. -/
theorem choose_rewrite_product (c : ℕ) (r X a b : Fin c → ℕ)
    (ha : ∀ j, a j ≤ X j) (hb : ∀ j, b j ≤ r j - X j) (hXr0 : ∀ j, X j ≤ r j) :
    (Finset.univ : Finset (Fin c)).prod (fun j => (Nat.choose (r j) (X j) * Nat.choose (X j) (a j) * Nat.choose (r j - X j) (b j))) =
      (Finset.univ : Finset (Fin c)).prod (fun j => (Nat.choose (r j) (X j - a j + b j) * Nat.choose (X j - a j + b j) (b j) * Nat.choose (r j - (X j - a j + b j)) (a j))) := by
  apply Finset.prod_congr rfl
  intro j _
  exact choose_rewrite_zero_cat_all (r j) (X j) (a j) (b j) (ha j) (hb j) (hXr0 j)

end FiniteDeck
end Shufflemath
