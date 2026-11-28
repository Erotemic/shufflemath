module

public import Shufflemath.FiniteDeck.TwoPileHist
public import Shufflemath.FiniteDeck.HistogramKernel

@[expose] public section

/-!
# Exchange-fiber biUnion (two-pile / two-color, G5capstone honest key math step)

The two-pile/two-color exchange fiber: the set of `(u, v)` pairs — left pick
(`Pick (twoPileCap N m ⟨0⟩) k`) and right pick (`Pick … ⟨1⟩ k`) — whose exchanged
allocation `fixedPairAlloc A ⟨0⟩ ⟨1⟩ k hij (u, v)` has the same colored
histogram `X'` as `X` (the fixed-pair two-pile exchange kernel of
`FixedPairExchange.lean`).

The honest key identity (`exchangedFiber_eq_biUnion`): when the exchanged
histogram has total mass `m`, the fiber **equals the biUnion of the per-`a0`
product sets** — `leftPickFamily a0 ×ˢ rightPickFamily b0`, where `a0` is the
left pick's color-0 count and `b0` is the right pick's color-0 count — **filtered
by `(X' 0).val ≥ (X 0).val - a0`**. The filter is essential: the plain biUnion
over all `a0` is strictly larger than the fiber (a pair in it still needs the
exchanged histogram to equal `X'`), so the honest equality requires the index
set thinned to the `a0` with the `D' ≥ K` Nat-truncation condition.

This is the honest decomposition the G5capstone numerator needs — it identifies
the sum-side fiber over the observation with the per-`a0` product biUnion, on
top of the already-landed `exch_pile0_colorZero` (the per-category color-0
count of the exchanged pile-0 set) and `fixedPairOwner_card` / the noise-card
identity.

## The fiber-card arc (sessions 141–143)

On top of the fiber = filtered-biUnion identity, this module landed the
fiber-card count at three strengths:

- `pickFamily` / `pickFamily_card` — the per-family binomial count (the family
  of pile-`i` `k`-subsets with exactly `a0` color-0 cards has card
  `choose (pile-0/1 color-0 count) a0 * choose (color-1 count) (k - a0)`),
  proved via the `mapPick` bijection onto `pileCardSet A i k`;
  `leftPickFamily_card` / `rightPickFamily_card` are the `i = 0` / `i = 1`
  specializations.
- `fiberBiUnion_card` / `exchangedFiber_card` — the fiber card as the sum over
  the filtered index set of the product of the two per-family counts (the
  summand kept as unexpanded `.card`s).
- `rightPickFamily_card_eq_zero` / `exchangedFiber_card_binomial` — the
  binomial subset-count fiber card: the sum over the restricted filter
  (`D' ≥ K ∧ b0 ≤ k`, where `b0(a0) = (X' 0).val - ((X 0).val - a0)`) of the
  product of the two per-family binomials. The `b0 ≤ k` side condition is
  essential — for `b0 > k` the right family is empty and the binomial formula
  would be wrong.
- `fixedPairKernel_histObs_mass` (session 143 update) — the **G5capstone
  numerator identification**: the pushforward of the fixed-pair kernel through
  the two-pile colored-histogram observation at `X'` equals the fiber card (the
  landed biUnion-sum) divided by the noise card `choose m k * choose (N - m) k`.
  This is the honest distribution-level bridge the G5capstone numerator needs:
  the fiber-card arc feeds the honest pushforward formula directly.

The remaining research-grade step (documented as parked) is the raw-allocation-chain
→ histogram-kernel pushforward identification across the general-`c` / multi-pile
scope (the recorded Sigma-lumping wall). The two-pile specialization at the
two-color / two-pile scope is now landed on top of the landed
`fixedPairKernel_histObs_mass_reduction`.
-/

namespace Shufflemath
namespace FiniteDeck

open Classical

/-- The left-pick family: the set of left picks with exactly `a0` color-0 cards. -/
noncomputable def leftPickFamily (N m : Nat) (color : Fin N → Fin 2) (A : Allocation N 2 (twoPileCap N m))
    (k a0 : Nat) : Finset (Pick (twoPileCap N m ⟨0, by omega⟩) k) :=
  (Finset.univ : Finset (Pick (twoPileCap N m ⟨0, by omega⟩) k)).filter
    (fun u => (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) = a0)

/-- The right-pick family: the set of right picks with exactly `b0` color-0 cards. -/
noncomputable def rightPickFamily (N m : Nat) (color : Fin N → Fin 2) (A : Allocation N 2 (twoPileCap N m))
    (k b0 : Nat) : Finset (Pick (twoPileCap N m ⟨1, by omega⟩) k) :=
  (Finset.univ : Finset (Pick (twoPileCap N m ⟨1, by omega⟩) k)).filter
    (fun v => (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) = b0)

/-- The fiber over X' of the exchanged-allocation observation. -/
noncomputable def exchangedFiber (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩) (X' : Hist2 N) :
    Finset (Pick (twoPileCap N m ⟨0, by omega⟩) k × Pick (twoPileCap N m ⟨1, by omega⟩) k) :=
  (Finset.univ : Finset (Pick (twoPileCap N m ⟨0, by omega⟩) k × Pick (twoPileCap N m ⟨1, by omega⟩) k)).filter
    (fun z => fixedPairHistObs N color (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij z) = X')

/-- The sum-side biUnion expression (the honest decomposition's RHS). The biUnion is
   over the `a0` with `(X' 0).val ≥ (histObs … pile-0 … ⟨0⟩).val - a0` — the
   Nat-truncation condition: the fiber is NOT the plain biUnion over all `a0`
   (the plain biUnion is larger than the fiber, since a pair `(u, v)` in it
   still needs the exchanged histogram to equal `X'`); the filtered index set is
   what makes the two-sided equality hold. -/
noncomputable def fiberBiUnion (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat) (X' : Hist2 N) :
    Finset (Pick (twoPileCap N m ⟨0, by omega⟩) k × Pick (twoPileCap N m ⟨1, by omega⟩) k) :=
  Finset.biUnion (Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0) (Finset.range (k + 1))) fun a0 =>
    leftPickFamily N m color A k a0 ×ˢ
      rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0))

/-- The per-color count of the left pick. -/
noncomputable def leftColor0 (N m : Nat) (color : Fin N → Fin 2) (A : Allocation N 2 (twoPileCap N m))
    (k : Nat) (u : Pick (twoPileCap N m ⟨0, by omega⟩) k) : Nat :=
  (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)))

/-- The per-color count of the right pick. -/
noncomputable def rightColor0 (N m : Nat) (color : Fin N → Fin 2) (A : Allocation N 2 (twoPileCap N m))
    (k : Nat) (v : Pick (twoPileCap N m ⟨1, by omega⟩) k) : Nat :=
  (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0)))

/-- The generic pick family: picks of pile `i` with exactly `a0` color-0 cards.
This is the parameterized form of `leftPickFamily` (`i = 0`) and `rightPickFamily`
(`i = 1`) — the same def, so the two specializations are defeq. -/
noncomputable def pickFamily (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (i : Fin 2) (k a0 : Nat) :
    Finset (Pick (twoPileCap N m i) k) :=
  (Finset.univ : Finset (Pick (twoPileCap N m i) k)).filter
    (fun u => (mapPick A i u |>.filter (fun x : Fin N => color x = 0)).card = a0)

/-- **Per-family count**: the family of pile-`i` `k`-subsets with exactly `a0`
color-0 cards has card `choose (color-0 count of pile i) a0 * choose (color-1 count of pile i) (k - a0)`.
Proved via the `mapPick` bijection onto `pileCardSet A i k` (`card_bij'` with the
`pickOfCardSet'` inverse — the landed round trips), then the landed
`pileSubset_fiber_card`. -/
theorem pickFamily_card (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (i : Fin 2) (k a0 : Nat) (ha0 : a0 ≤ k) :
    (pickFamily N m color A i k a0).card =
      Nat.choose ((pileCard A i).filter (fun x : Fin N => color x = 0)).card a0 *
        Nat.choose ((pileCard A i).filter (fun x : Fin N => color x = 1)).card (k - a0) := by
  classical
  have hbij : (pickFamily N m color A i k a0).card =
      ((Finset.powersetCard k (pileCard A i)).filter
        (fun W => (W.filter (fun x : Fin N => color x = 0)).card = a0)).card := by
    refine Finset.card_bij'
      (fun u _hu => mapPick A i u)
      (fun W hW => by
        rw [Finset.mem_filter] at hW
        exact pickOfCardSet' A i W (fun x hx => (Finset.mem_powersetCard.mp hW.1).1 hx)
          (Finset.mem_powersetCard.mp hW.1).2)
      ?_ ?_ ?_ ?_
    · intro u hu
      simp only [pickFamily, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hu ⊢
      exact ⟨⟨mapPick_subset A i u, mapPick_card A i u⟩, hu⟩
    · intro W hW
      simp only [pickFamily, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hW ⊢
      have hsub := hW.1.1
      have hcard := hW.1.2
      have hval : mapPick A i (pickOfCardSet' A i W (fun x hx => hsub hx) hcard) = W :=
        mapPick_pickOfCardSet' A i W (fun x hx => hsub hx) hcard
      rw [hval]
      exact hW.2
    · intro u hu
      simp only [pickFamily, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      show pickOfCardSet' A i (mapPick A i u) (fun x hx => mapPick_subset A i u hx)
          (mapPick_card A i u) = u
      exact pickOfCardSet'_mapPick A i k u
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hW ⊢
      exact mapPick_pickOfCardSet' A i W (fun x hx => hW.1.1 hx) hW.1.2
  rw [hbij]
  exact pileSubset_fiber_card N color (pileCard A i) k a0 ha0

/-- The left-pick family count (the `i = 0` specialization). -/
theorem leftPickFamily_card (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k a0 : Nat) (ha0 : a0 ≤ k) :
    (leftPickFamily N m color A k a0).card =
      Nat.choose ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)).card a0 *
        Nat.choose ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 1)).card (k - a0) :=
  pickFamily_card N m color A ⟨0, by omega⟩ k a0 ha0

/-- The right-pick family count (the `i = 1` specialization). -/
theorem rightPickFamily_card (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k b0 : Nat) (hb0 : b0 ≤ k) :
    (rightPickFamily N m color A k b0).card =
      Nat.choose ((pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 0)).card b0 *
        Nat.choose ((pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 1)).card (k - b0) :=
  pickFamily_card N m color A ⟨1, by omega⟩ k b0 hb0

/-- **Main case: the fiber is the biUnion** — when the exchanged histogram
    has total mass `m`, the fiber equals the biUnion of the per-`a0` product
    sets (filtered by `(X' 0).val ≥ (X 0).val - a0`). The honest key math step of
    the G5capstone decomposition. Forward direction: `mem_filter.mpr` with the
    `D' ≥ K` condition derived from the color-0 identity `(X 0).val - a0 + b0(v) = (X' 0).val`.
    Reverse direction: `hV` substitutes the right-side color-0 count; the
    `D' ≥ K` condition from the filtered biUnion is what makes `omega` close
    the color-0 condition in both Nat-truncated cases. -/
theorem exchangedFiber_eq_biUnion (N m : Nat) (hm : m ≤ N)
    (color : Fin N → Fin 2)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat) (X' : Hist2 N)
    (hsum : (X' 0).val + (X' 1).val = m) :
    exchangedFiber N m color A k hij X' = fiberBiUnion N m color A k X' := by
  ext z
  rcases z with ⟨u, v⟩
  simp only [exchangedFiber, fiberBiUnion, leftPickFamily, rightPickFamily,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
  constructor
  · intro h
    have h0' : (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨0, by omega⟩).val = (X' 0).val := by
      exact (histObs_eq_iff N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) X').mp h ⟨0, by omega⟩
    rw [exch_pile0_colorZero N color hm A k hij u v] at h0'
    -- h0' : (X 0).val - a0(u) + b0(v) = (X' 0).val
    have ha0_le : (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) ≤ k := by
      have hsub : (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)) ⊆ mapPick A ⟨0, by omega⟩ u :=
        Finset.filter_subset _ _
      have hcard : (mapPick A ⟨0, by omega⟩ u).card = k := mapPick_card A ⟨0, by omega⟩ u
      have hLE : ((mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)).card) ≤ (mapPick A ⟨0, by omega⟩ u).card := by
        exact Finset.card_le_card hsub
      omega
    have ha0_le_X0 : (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) ≤ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val := by
      have hsub2 : (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)) ⊆ (pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 : x ∈ pileCard A ⟨0, by omega⟩ := mapPick_subset A ⟨0, by omega⟩ u hx.1
        exact Finset.mem_filter.mpr ⟨hx1, hx.2⟩
      have hLE2 : ((mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)).card) ≤ ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)).card :=
        Finset.card_le_card hsub2
      exact hLE2
    have hb0_le_X1 : (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) ≤ (histObs N color (pileCard A ⟨1, by omega⟩) ⟨0, by omega⟩).val := by
      have hsub3 : (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0)) ⊆ (pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 0) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 : x ∈ pileCard A ⟨1, by omega⟩ := mapPick_subset A ⟨1, by omega⟩ v hx.1
        exact Finset.mem_filter.mpr ⟨hx1, hx.2⟩
      have hLE3 : ((mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0)).card) ≤ ((pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 0)).card :=
        Finset.card_le_card hsub3
      exact hLE3
    have ha0_u_lt : (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) < k + 1 := by
      have h : (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) ≤ k := ha0_le
      omega
    have ha0_ge : (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val -
        (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) := by
      have h0'rw : (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val -
          (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) +
          (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) = (X' 0).val := h0'
      omega
    refine ⟨Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)),
      ⟨Finset.mem_range.mpr ha0_u_lt, ha0_ge⟩, ?_, ?_⟩
    · exact rfl
    · have hb0 : (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) =
          (X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val -
            (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)))) := by
        have h0'rw : (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val -
            (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) +
            (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) = (X' 0).val := h0'
        omega
      exact hb0
  · intro h
    obtain ⟨a0, hmem, ⟨hU, hV⟩⟩ := h
    have hKD : (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0 := hmem.2
    have ha0_le_X0_rev : a0 ≤ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val := by
      have hX0_def : (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val = ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)).card := rfl
      have hsub2 : (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)) ⊆ (pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hx1 : x ∈ pileCard A ⟨0, by omega⟩ := mapPick_subset A ⟨0, by omega⟩ u hx.1
        exact Finset.mem_filter.mpr ⟨hx1, hx.2⟩
      have hLE2 : ((mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0)).card) ≤ ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)).card :=
        Finset.card_le_card hsub2
      omega
    -- hU : a0(u) = a0
    -- hV : b0(v) = (X' 0).val - ((X 0).val - a0)
    have hcomp : (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨0, by omega⟩).val =
        (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val -
          (Finset.card (mapPick A ⟨0, by omega⟩ u |>.filter (fun x : Fin N => color x = 0))) +
          (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) :=
      exch_pile0_colorZero N color hm A k hij u v
    rw [exch_pile0_colorZero N color hm A k hij u v, hU, hV] at hcomp
    -- hcomp : (X 0).val - a0 + ((X' 0).val - (X 0).val + a0) = (X' 0).val  [closed]
    have h0' : (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨0, by omega⟩).val = (X' 0).val := by
      rw [exch_pile0_colorZero N color hm A k hij u v, hU, hV]
      omega
    have h1' : (histObs N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) ⟨1, by omega⟩).val = (X' 1).val := by
      have hcard_exchanged : (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩).card = m := by
        have h : (Finset.univ.filter (fun x => fixedPairOwner A ⟨0, by omega⟩ ⟨1, by omega⟩ k (u,v) x = ⟨0, by omega⟩)).card = twoPileCap N m ⟨0, by omega⟩ := by
          exact fixedPairOwner_card A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v) ⟨0, by omega⟩
        show (Finset.univ.filter (fun x => (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)).val x = ⟨0, by omega⟩)).card = m
        rw [show (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)).val = fixedPairOwner A ⟨0, by omega⟩ ⟨1, by omega⟩ k (u,v) from rfl]
        rw [h]
        simp [twoPileCap]
      have hcolor_0 : ((pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩).filter (fun x => color x = 0)).card = (X' 0).val := by
        exact h0'
      have hsplit := card_split N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩)
      have hcard_color1 : ((pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩).filter (fun x => color x = 1)).card = (X' 1).val := by
        omega
      exact hcard_color1
    exact (histObs_eq_iff N color (pileCard (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij (u,v)) ⟨0, by omega⟩) X').mpr
      (fun c => by
        match c with
        | ⟨0, _⟩ => exact h0'
        | ⟨1, _⟩ => exact h1')

/-- **BiUnion card**: the card of the filtered biUnion (the fiber, by the landed
equation) is the sum over the filtered index set of the product of the two
per-family counts. -/
theorem fiberBiUnion_card (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat) (X' : Hist2 N) :
    (fiberBiUnion N m color A k X').card =
      ∑ a0 ∈ Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)
          (Finset.range (k + 1)),
        (leftPickFamily N m color A k a0).card *
          (rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0))).card := by
  classical
  have hdisj : (↑(Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0) (Finset.range (k + 1))) : Set Nat).PairwiseDisjoint
      (fun a0 => leftPickFamily N m color A k a0 ×ˢ
        rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0))) := by
    intros a _ b _ hne
    change Disjoint (leftPickFamily N m color A k a ×ˢ rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a))) _
    rw [Finset.disjoint_iff_ne]
    intro x hx y hy heq
    simp only [leftPickFamily, rightPickFamily, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hy
    subst heq
    exact hne (hx.1.symm.trans hy.1)
  rw [fiberBiUnion, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro a0 _
  rw [Finset.card_product]

/-- **Fiber card**: the card of the exchanged-allocation fiber (which equals the
filtered biUnion by the landed `exchangedFiber_eq_biUnion`) is the sum over the
filtered index set of the product of the two per-family counts. -/
theorem exchangedFiber_card (N m : Nat) (hm : m ≤ N) (color : Fin N → Fin 2)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat) (X' : Hist2 N)
    (hsum : (X' 0).val + (X' 1).val = m) :
    (exchangedFiber N m color A k hij X').card =
      ∑ a0 ∈ Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)
          (Finset.range (k + 1)),
        (leftPickFamily N m color A k a0).card *
          (rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0))).card := by
  rw [exchangedFiber_eq_biUnion N m hm color hij A k X' hsum]
  exact fiberBiUnion_card N m color A k X'

/-- **Empty right family**: when `b0 > k` the right pick family is empty (a `k`-subset
cannot have more than `k` color-0 cards), so its card is `0`. -/
theorem rightPickFamily_card_eq_zero (N m : Nat) (color : Fin N → Fin 2)
    (A : Allocation N 2 (twoPileCap N m)) (k b0 : Nat) (hb0 : k < b0) :
    (rightPickFamily N m color A k b0).card = 0 := by
  rw [Finset.card_eq_zero]
  apply Finset.filter_eq_empty_iff.mpr
  intro v _ hcard
  have hle : (Finset.card (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0))) ≤ k := by
    have hsub : (mapPick A ⟨1, by omega⟩ v |>.filter (fun x : Fin N => color x = 0)) ⊆ mapPick A ⟨1, by omega⟩ v :=
      Finset.filter_subset _ _
    have hcard : (mapPick A ⟨1, by omega⟩ v).card = k := mapPick_card A ⟨1, by omega⟩ v
    exact (Finset.card_le_card hsub).trans_eq hcard
  omega

/-- **Binomial fiber card**: the fiber card as the sum over the if-split
index set of the product of the two per-family binomials. The `b0 ≤ k` side
condition is kept explicit: when `b0 > k` the right family is empty (its card is
`0`), so the honest binomial expression is only exact for the restricted filter. -/
theorem exchangedFiber_card_binomial (N m : Nat) (hm : m ≤ N) (color : Fin N → Fin 2)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat) (X' : Hist2 N)
    (hsum : (X' 0).val + (X' 1).val = m) :
    (exchangedFiber N m color A k hij X').card =
      ∑ a0 ∈ Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0 ∧
          ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)) ≤ k)
          (Finset.range (k + 1)),
        (Nat.choose ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 0)).card a0 *
          Nat.choose ((pileCard A ⟨0, by omega⟩).filter (fun x : Fin N => color x = 1)).card (k - a0)) *
        (Nat.choose ((pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 0)).card
            ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)) *
          Nat.choose ((pileCard A ⟨1, by omega⟩).filter (fun x : Fin N => color x = 1)).card
            (k - ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)))) := by
  classical
  rw [exchangedFiber_card N m hm color hij A k X' hsum]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a0 ha0
  rw [Finset.mem_range] at ha0
  by_cases hK : (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0
  · by_cases hb : ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)) ≤ k
    · rw [ite_eq_left (by exact hK), ite_eq_left (by exact ⟨hK, hb⟩)]
      have ha0_le : a0 ≤ k := by omega
      rw [leftPickFamily_card N m color A k a0 ha0_le]
      rw [rightPickFamily_card N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)) hb]
    · rw [ite_eq_left (by exact hK), ite_eq_right (by rintro ⟨_, h2⟩; exact hb h2)]
      rw [rightPickFamily_card_eq_zero N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)) (not_le.mp hb)]
      exact mul_zero _
  · rw [ite_eq_right (by exact hK), ite_eq_right (by rintro ⟨h1, _⟩; exact hK h1)]

/-- **G5capstone numerator identification (two-pile / two-color scope):** the
histogram-level law — the pushforward of the fixed-pair kernel through the
two-pile colored-histogram observation — at `X'` equals the fiber card (the
landed sum of the per-`a0` product binomials) divided by the noise card. This is
the honest distribution-level bridge the G5capstone capstone stands on: the
fiber-card arc (`exchangedFiber_card`) feeds the honest pushforward formula. -/
theorem fixedPairKernel_histObs_mass (N m : Nat) (hm : m ≤ N) (color : Fin N → Fin 2)
    (hij : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩)
    (A : Allocation N 2 (twoPileCap N m)) (k : Nat)
    (hki : k ≤ twoPileCap N m ⟨0, by omega⟩) (hkj : k ≤ twoPileCap N m ⟨1, by omega⟩)
    (X' : Hist2 N) (hsum : (X' 0).val + (X' 1).val = m) :
    Dist.mass ((fixedPairKernel A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij hki hkj).map
      (fixedPairHistObs N color)) X' =
      (↑(∑ a0 ∈ Finset.filter (fun a0 => (X' 0).val ≥ (histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0)
          (Finset.range (k + 1)),
        (leftPickFamily N m color A k a0).card *
          (rightPickFamily N m color A k ((X' 0).val - ((histObs N color (pileCard A ⟨0, by omega⟩) ⟨0, by omega⟩).val - a0))).card) : Rat) /
        (↑(Nat.choose m k * Nat.choose (N - m) k) : Rat) := by
  classical
  rw [fixedPairKernel_histObs_mass_reduction hm color hij A k hki hkj X']
  show (↑((Finset.univ.filter (fun z : Pick (twoPileCap N m ⟨0, by omega⟩) k × Pick (twoPileCap N m ⟨1, by omega⟩) k =>
      fixedPairHistObs N color (fixedPairAlloc A ⟨0, by omega⟩ ⟨1, by omega⟩ k hij z) = X')).card : Rat) /
    (Fintype.card (Pick (twoPileCap N m ⟨0, by omega⟩) k × Pick (twoPileCap N m ⟨1, by omega⟩) k) : Rat)) = _
  rw [← exchangedFiber_card N m hm color hij A k X' hsum]
  rw [noise_card_choose N m]
  rfl

end FiniteDeck
end Shufflemath
