module

public import Mathlib.Tactic
public import Shufflemath.FiniteDeck.ArbitraryPileLift
public import Shufflemath.FiniteDeck.HistogramProtocol

@[expose] public section

namespace Shufflemath
namespace FiniteDeck

/-!
# §3b typed positive-control witness: the 54-operation six-card protocol

Finish guide §3b (`docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md`)
fixes a concrete witness for the arbitrary-pile certified optimizer:

- `N = 6`, three piles with caps `(2, 2, 2)`, colors = original-owner piles;
- the ordered size-one pair-exchange schedule `[(0,1,1), (0,2,1), (1,2,1)]`
  repeated four times — 12 sampled exchanges;
- then 14 physical binary riffles in EACH of the three piles (42 riffle
  operations);
- unit cost, so the declared protocol cost is `12 * 1 + 3 * (14 * 1) = 54`.

Oracle evidence (not re-derived in Lean): `dev/qwen-hints/2026-12-09/check_remaining_identities.py`
and its captured log `identities-check.log` confirm that the first passing prefix is
12 exchanges, the exact allocation-level TV of the 12-exchange quotient run is
`8191/11796480`, the conservative budget `8191/11796480 + 3/16384 = 10351/11796480`
is below `1/1000`, and the accompanying literal named-deck simulation of all 54
operations gives actual deck TV `8191/11796480` for sorted position matching.  Per
the guide, the general certificate below need not assume that particular matching —
the deck-level bound follows from the quotient/lift/terminal machinery, not from an
assertion of exact full-deck TV for every matching — and 54 operations are not
claimed to be globally minimal.

What this module adds in Lean:

1. the typed instantiation of `arbitraryPile_deck_certificate` at this exact
   protocol (`witness3b_deck_certificate`), over the executable pair-exchange list
   `wxs` and its physical riffle terminal;
2. the declared cost theorem `witness3b_cost : CostedKernel.protocolCost wproto = 54`
   — the guide's "one actual physical list and its cost in the operational theorem";
3. the exact histogram-telescope value `witness3b_telescope : ... = 3/16384`;
4. the readout bridge `w_readout_mass`: the quotient-run mass at any observation
   point equals the executable table-law readout
   `tableProb (execTableLaw wsteps [(wT0, 1)])`, via `execTableLaw_represents`
   started from the point-mass base case;
5. the stationary-margin cast `witness3b_stationary_mass` (a direct cast of
   `feasibleTable_stationary_mass`, no new mathematics) and the half-sum TV form
   `witness3b_hist_tv`.

The exact numeric TV values stay oracle-confirmed evidence: the library schedule
evaluator `execTableLaw` is `noncomputable` (it enumerates destination finsets
via `Finset.toList`, and the observation point `tableObs` rests on the
noncomputable reachable-histogram witness), so the mass values are not
kernel-decidable inside Lean.  The Lean layer delivers the typed
instantiation, the executable readout bridge, and the cost/telescope facts by
proof over the finite witness data.
-/

/-- Three piles with caps `(2, 2, 2)` on six cards. -/
def wn : Fin 3 → Nat := fun _ => 2

theorem whsum : (∑ i : Fin 3, wn i) = 6 := by decide

/-- The block pile layout for `wn`. -/
def wP : Fin 3 → Finset (Fin 6) := blockCap 6 3 wn

theorem whP : IsPartition wP := blockIsPartition 6 3 wn whsum

/-- The block capacities, definitionally the `wn` caps. -/
def wnB : Fin 3 → Nat := fun i => (wP i).card

theorem whsumB : (∑ i : Fin 3, wnB i) = 6 := blockCapSum 6 3 wn whsum

theorem wnB_two (i : Fin 3) : wnB i = 2 := by
  show (blockCap 6 3 wn i).card = 2
  rw [blockCap_card 6 3 wn whsum]
  rfl

/-- The starting deck: the identity permutation. -/
def wA0 : Deck 6 := 1

/-- The original-owner allocation observed from `wA0`. -/
noncomputable def wA0obs : Allocation 6 3 wnB := obsAlloc wP whP wA0

/-- Colors are original-owner piles. -/
noncomputable def wcolor : Fin 6 → Fin 3 := wA0obs.val

/-- The initial histogram table: every card sits in its owner's diagonal cell. -/
def wT0 : Fin 3 → Fin 3 → Nat := fun i j => if i = j then 2 else 0

/-- Fourteen binary riffles per pile. -/
def wt : Fin 3 → Nat := fun _ => 14

theorem w_colorPartition_card (j : Fin 3) : (colorPartition wcolor j).card = 2 := by
  show (pileCard wA0obs j).card = 2
  rw [pileCard_card wA0obs j, wnB_two]

theorem wT0feas : tableFeasible wcolor wnB wT0 := by
  refine ⟨?_, ?_⟩
  · intro i
    rw [wnB_two i]
    fin_cases i <;> decide
  · intro j
    rw [w_colorPartition_card j]
    fin_cases j <;> decide

/-- One size-one exchange step between distinct piles `i`, `j`. -/
def wStep (i j : Fin 3) (hij : i ≠ j) : TableStep wnB :=
  ⟨i, j, 1, hij, by rw [wnB_two]; decide, by rw [wnB_two]; decide⟩

/-- The ordered triple `[(0,1,1), (0,2,1), (1,2,1)]`. -/
def wtriple : List (TableStep wnB) :=
  [wStep 0 1 (by decide), wStep 0 2 (by decide), wStep 1 2 (by decide)]

/-- The 12-step schedule: the triple repeated four times — the Python oracle's
`[(0,1,1),(0,2,1),(1,2,1)] * 4` (block repetition, confirmed against
`dev/qwen-hints/2026-12-09/check_remaining_identities.py`). -/
def wsteps : List (TableStep wnB) := wtriple ++ wtriple ++ wtriple ++ wtriple

/-- The same schedule as legal fixed-pair exchanges on the block layout. -/
def wStepToPair (s : TableStep wnB) : PairExchange 3 wnB :=
  ⟨s.i, s.j, s.k, s.hij, s.hki, s.hkj⟩

def wxs : List (PairExchange 3 wnB) := wsteps.map wStepToPair

/-- The full 54-operation physical protocol list: the 12 costed pair exchanges
(unit cost) followed by the 42-riffle physical terminal. -/
noncomputable def wproto : List (CostedKernel (Deck 6)) :=
  (wxs.map fun s => PairExchange.exchangeCosted whsum s 1 zero_le_one) ++
    physicalRiffleList 6 3 wn whsum wt (fun _ => 1) (fun _ => zero_le_one)

/-- The histogram-observation carrier for this witness: reachable signed
histograms of the three-pile, three-color original-owner quotient. -/
abbrev wObs : Type :=
  @GenericQuotient.ReachObs (Allocation 6 3 wnB) (Fin 3 × Fin 3 → Int) (signedHist wcolor)

noncomputable instance instDecidableEqWObs : DecidableEq wObs :=
  fun a b => Classical.propDecidable (a = b)

noncomputable instance instFintypeWObs : Fintype wObs :=
  Fintype.ofSurjective (histObserve 6 3 3 wnB wcolor)
    (GenericQuotient.observe_surjective (signedHist wcolor))

instance instNonemptyAllocWObs : Nonempty (Allocation 6 3 wnB) :=
  nonemptyOfSumCapacities 6 3 wnB whsumB

/-- The initial observation is the diagonal table: `histObserve wA0obs` is the
point mass at `tableObs wT0`. -/
theorem wh0 : histObserve 6 3 3 wnB wcolor wA0obs = tableObs wT0feas := by
  refine Subtype.ext ?_
  rw [tableObs_val]
  funext z
  show signedHist wcolor wA0obs z = ((wT0 z.1 z.2 : Nat) : Int)
  rcases z with ⟨a, b⟩
  show signedHist wcolor wA0obs (a, b) = ((wT0 a b : Nat) : Int)
  by_cases hab : a = b
  · -- diagonal cell `(a, a)`: exactly the two cards of pile `a`
    rw [← hab]
    have hcell : ∀ x : Fin 6, ownerCell wcolor wA0obs x = (a, a) ↔ wA0obs.val x = a := by
      intro x
      have hco : ownerCell wcolor wA0obs x = (wA0obs.val x, wA0obs.val x) := rfl
      rw [hco, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
    have hfilter : (Finset.univ.filter (fun x : Fin 6 => ownerCell wcolor wA0obs x = (a, a))) =
        Finset.univ.filter (fun x : Fin 6 => wA0obs.val x = a) :=
      Finset.filter_congr (fun x _ => hcell x)
    have hcard2 : (Finset.univ.filter (fun x : Fin 6 =>
        ownerCell wcolor wA0obs x = (a, a))).card = 2 := by
      rw [hfilter]
      show (pileCard wA0obs a).card = 2
      rw [pileCard_card wA0obs a, wnB_two]
    have h1 : signedHist wcolor wA0obs (a, a) = (2 : Int) := by
      show ((Finset.univ.filter (fun x : Fin 6 =>
          ownerCell wcolor wA0obs x = (a, a))).card : Int) = 2
      rw [hcard2]
      rfl
    rw [h1]
    show (2 : Int) = ((wT0 a a : Nat) : Int)
    have hwT0 : wT0 a a = 2 := by simp [wT0]
    rw [hwT0]
    rfl
  · -- off-diagonal cell `(a, b)`, `a ≠ b`: no card maps there
    have hempty : (Finset.univ.filter
        (fun x : Fin 6 => ownerCell wcolor wA0obs x = (a, b))) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr ?_
      intro x _ h
      have h1 : wA0obs.val x = a := congrArg Prod.fst h
      have h2 : wA0obs.val x = b := congrArg Prod.snd h
      exact hab (h1.symm.trans h2)
    have hcard0 : signedHist wcolor wA0obs (a, b) = (0 : Int) := by
      show ((Finset.univ.filter
          (fun x : Fin 6 => ownerCell wcolor wA0obs x = (a, b))).card : Int) = 0
      rw [hempty]
      simp
    rw [hcard0]
    show (0 : Int) = ((wT0 a b : Nat) : Int)
    have hwT0 : wT0 a b = 0 := by simp [wT0, hab]
    rw [hwT0]
    rfl

/-- The per-pile collision telescope of the witness terminal: three piles,
fourteen riffles each, caps `(2,2,2)` — `3 * (C(2,2) / 2^14) = 3/16384`. -/
theorem witness3b_telescope : pileTelescopeBound 3 wn (fun i => 2 ^ wt i) = 3 / 16384 := by
  have hfr : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  rw [pileTelescopeBound, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt, wn]
  norm_num

/-- The declared cost of the witness protocol list: 12 unit-cost exchanges plus
42 unit-cost riffles = **54 operations** (guide §3b). -/
theorem witness3b_cost : CostedKernel.protocolCost wproto = 54 := by
  have h := arbitraryPile_protocol_cost 6 3 wn whsum wt (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one wxs
  have h' : CostedKernel.protocolCost wproto =
      (wxs.length : Rat) * 1 + ((List.finRange 3).map (fun i => (wt i : Rat) * 1)).sum := h
  rw [h']
  have hlen : wxs.length = 12 := rfl
  have hfr : List.finRange 3 = [(0 : Fin 3), 1, 2] := by decide
  rw [hlen, hfr]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, wt]
  norm_num

/-- The witness exchange list, read through the histogram quotient, is exactly the
image of the table schedule under `fixedPairQuotient`. -/
theorem w_quotient_map :
    wxs.map (fun s => PairExchange.quotient wcolor s) =
      wsteps.map (fun s => fixedPairQuotient wcolor s.i s.j s.k s.hij s.hki s.hkj) := by
  simp only [wxs, List.map_map]
  congr 1

/-- Generic bridge: applying the composed quotient kernels of a table schedule is
the schedule's `tableLaw` on distributions. -/
theorem w_compList_tableLaw
    {N' p' c' : Nat} {n' : Fin p' → Nat} {color' : Fin N' → Fin c'}
    (steps : List (TableStep n'))
    (mu : Dist (@GenericQuotient.ReachObs (Allocation N' p' n')
      (Fin p' × Fin c' → Int) (signedHist color'))) :
    FiniteKernel.apply mu
      (compList (steps.map fun s =>
        fixedPairQuotient color' s.i s.j s.k s.hij s.hki s.hkj)) =
      tableLaw steps mu := by
  induction steps generalizing mu with
  | nil =>
      simp only [List.map_nil, compList_nil, FiniteKernel.apply_id_left]
      rfl
  | cons s ss ih =>
      rw [List.map_cons, apply_compList]
      have hfold : tableLaw (s :: ss) mu =
          tableLaw ss (FiniteKernel.apply mu
            (fixedPairQuotient color' s.i s.j s.k s.hij s.hki s.hkj)) := rfl
      rw [hfold]
      exact ih _

/-- **Executable readout bridge**: the mass at any observation point after the
12-step witness quotient run equals the executable table-law readout started from
the diagonal point mass — via `execTableLaw_represents` from the point-mass base
case `representsTables_pointMass`. -/
theorem w_readout_mass (x : wObs) :
    Dist.mass
      (FiniteKernel.apply (Dist.pointMass (tableObs wT0feas))
        (compList (wxs.map fun s => PairExchange.quotient wcolor s))) x =
      tableProb (execTableLaw wsteps [(wT0, 1)]) x := by
  rw [w_quotient_map, w_compList_tableLaw wsteps]
  exact ((execTableLaw_represents (FI := instFintypeWObs) (DEQ := instDecidableEqWObs)
    wsteps [(wT0, 1)] (Dist.pointMass (tableObs wT0feas))
    (representsTables_pointMass (DEQ := instDecidableEqWObs) wT0feas)).2.2 x).symm

/-- The stationary margin of the witness quotient is the exact factorial formula
of `feasibleTable_stationary_mass` (cast only, no new mathematics): at every
observation point `x`, the stationary mass is
`(∏ n_i! · ∏ r_j!) / (N! · ∏ H(i,j)!)` with `H = tableOf x`. -/
theorem witness3b_stationary_mass (x : wObs) :
    Dist.mass (histStationary 6 3 3 wnB whsumB wcolor) x =
      (∏ i : Fin 3, Nat.factorial (wnB i) : Rat) *
        (∏ j : Fin 3, Nat.factorial ((colorPartition wcolor j).card) : Rat) /
        ((Nat.factorial 6 : Rat) * ∏ z : Fin 3 × Fin 3,
          Nat.factorial (tableOf x z.1 z.2) : Rat) := by
  classical
  have hstat : histStationary 6 3 3 wnB whsumB wcolor =
      (GSR.uniformDist (Allocation 6 3 wnB)).map (histObserve 6 3 3 wnB wcolor) := rfl
  rw [hstat, GenericPairObservation.uniformMap_mass_card (histObserve 6 3 3 wnB wcolor) x]
  have hpred : ∀ A : Allocation 6 3 wnB,
      histObserve 6 3 3 wnB wcolor A = x ↔ signedHist wcolor A = x.val := by
    intro A
    constructor
    · intro h
      exact congrArg Subtype.val h
    · intro h
      exact Subtype.ext h
  rw [Finset.filter_congr (fun A _ => hpred A), ← Fintype.card_subtype]
  have hcast : x.val = signedHist wcolor
      (feasibleAlloc wnB wcolor (tableOf x) (tableFeasible_tableOf x).2
        (tableFeasible_tableOf x).1) :=
    (cast_tableOf_eq_val x).symm.trans
      (feasibleAlloc_signedHist wnB wcolor (tableOf x) (tableFeasible_tableOf x).2
        (tableFeasible_tableOf x).1).symm
  rw [hcast]
  exact feasibleTable_stationary_mass wnB wcolor (tableOf x)
    (tableFeasible_tableOf x).2 (tableFeasible_tableOf x).1 whsumB

/-- The witness histogram TV in half-sum form: the exact pointwise readout minus
the exact stationary factorial formula, summed over all observation points.  The
oracle log evaluates this sum to `8191/11796480`. -/
theorem witness3b_hist_tv :
    Dist.tv
      (FiniteKernel.apply
        (Dist.pointMass (histObserve 6 3 3 wnB wcolor wA0obs))
        (compList (wxs.map fun s => PairExchange.quotient wcolor s)))
      (histStationary 6 3 3 wnB whsumB wcolor) =
    (1 / 2 : Rat) * Finset.sum Finset.univ
      (fun x : wObs =>
        |tableProb (execTableLaw wsteps [(wT0, 1)]) x -
          ((∏ i : Fin 3, Nat.factorial (wnB i) : Rat) *
            (∏ j : Fin 3, Nat.factorial ((colorPartition wcolor j).card) : Rat) /
            ((Nat.factorial 6 : Rat) * ∏ z : Fin 3 × Fin 3,
              Nat.factorial (tableOf x z.1 z.2) : Rat))|) := by
  have hpoint : ∀ x : wObs,
      |Dist.mass
          (FiniteKernel.apply (Dist.pointMass (tableObs wT0feas))
            (compList (wxs.map fun s => PairExchange.quotient wcolor s))) x -
        Dist.mass (histStationary 6 3 3 wnB whsumB wcolor) x| =
        |tableProb (execTableLaw wsteps [(wT0, 1)]) x -
          ((∏ i : Fin 3, Nat.factorial (wnB i) : Rat) *
            (∏ j : Fin 3, Nat.factorial ((colorPartition wcolor j).card) : Rat) /
            ((Nat.factorial 6 : Rat) * ∏ z : Fin 3 × Fin 3,
              Nat.factorial (tableOf x z.1 z.2) : Rat))| := by
    intro x
    rw [w_readout_mass, witness3b_stationary_mass]
  have h0 : Dist.pointMass (histObserve 6 3 3 wnB wcolor wA0obs) =
      Dist.pointMass (tableObs wT0feas) :=
    congrArg Dist.pointMass wh0
  rw [h0]
  simp only [Dist.tv, vectorTV]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => hpoint x)

/-- **§3b typed positive-control certificate**: the full 54-operation physical
protocol (`wproto`: the 12-exchange schedule repeated from
`[(0,1,1),(0,2,1),(1,2,1)]`, then 14 riffles per pile, unit cost) drives the
six-card deck from the identity to within

`3/16384 + histTV`

of the uniform deck law, where `histTV` is the witness histogram TV in exact
half-sum form.  This is the typed instantiation of the arbitrary-pile deck
certificate at the guide's positive-control witness; the oracle log evaluates the
half-sum to `8191/11796480`, giving the conservative budget
`10351/11796480 < 1/1000`.  The bound does not assume sorted position matching
and does not claim 54 is globally minimal. -/
theorem witness3b_deck_certificate :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass wA0)
        (ProtocolCertificate.kernelOfCosted wproto))
      (GSR.uniformDist (Deck 6)) ≤
    (3 / 16384 : Rat) + (1 / 2 : Rat) * Finset.sum Finset.univ
      (fun x : wObs =>
        |tableProb (execTableLaw wsteps [(wT0, 1)]) x -
          ((∏ i : Fin 3, Nat.factorial (wnB i) : Rat) *
            (∏ j : Fin 3, Nat.factorial ((colorPartition wcolor j).card) : Rat) /
          ((Nat.factorial 6 : Rat) * ∏ z : Fin 3 × Fin 3,
            Nat.factorial (tableOf x z.1 z.2) : Rat))|) := by
  have hcert := arbitraryPile_deck_certificate 6 3 wn whsum wt (fun _ => 1)
    (fun _ => zero_le_one) 1 zero_le_one wA0 wxs
    (FI := instFintypeWObs) (DEQ := instDecidableEqWObs) (NE := instNonemptyAllocWObs)
  rw [witness3b_telescope] at hcert
  have h' : Dist.tv
      (FiniteKernel.apply (Dist.pointMass wA0)
        (ProtocolCertificate.kernelOfCosted wproto))
      (GSR.uniformDist (Deck 6)) ≤
      (3 / 16384 : Rat) +
        Dist.tv
          (FiniteKernel.apply
            (Dist.pointMass
              (histObserve 6 3 3 wnB wcolor wA0obs))
            (compList (wxs.map fun s => PairExchange.quotient wcolor s)))
          (histStationary 6 3 3 wnB whsumB wcolor) := hcert
  rw [witness3b_hist_tv] at h'
  exact h'

end FiniteDeck
end Shufflemath