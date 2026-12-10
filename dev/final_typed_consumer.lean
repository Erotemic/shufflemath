/-
  Compiled final typed consumer (finish guide §5,
  `docs/planning/proof-strategies/2026-12-09-finish-after-9181298.md`).

  This is a standalone verification target — it is NOT imported into the
  production library and is never used as an axiom.  It compiles the intended
  propositions of the operator template `dev/qwen-hints/2026-12-07/ConsumerDraft.lean`
  against the *actual* production exports, and adds the guide's further
  requirements:

    * the actual basis `blProjectedModeBasis`, with family equality to the
      independent reference mode `refMode` (a proof-irrelevance bridge);
    * the List-fold reference radius `refRho` equal to the Finset-fold
      production `blSpectralRadius` (both enumerate the max over modes
      `1..d`);
    * both exact TV bounds (point-start upper, worst-start lower);
    * all-start literal-list mixed soundness and unit cost;
    * weighted selection;
    * the named radius pins (eight-card, Commander);
    * the R1 fiber-cut-reset correspondence (`fiber_cut_reset`);
    * the arbitrary-pile positive control (the §3b six-card witness).

  The guide also lists a "periodic" positive control.  No periodicity theorem
  exists in the compiled library: the periodic / balanced case is a documented
  counterexample scenario (ledger entry 2026-12-07; strategy note
  2026-11-20 — a full exchange at `N=4, m=2, k=2` creates disconnected
  two-cycles), not a compiled result.  Nothing is fabricated here; the
  compiled positive control is the arbitrary-pile six-card witness above.

  The independent reference definitions `refDegree` / `refMode` / `refRho`
  mirror the operator template verbatim; the equivalence lemmas below check
  that they coincide with the production names.  At acceptance the operator
  compares these types with the template and the axiom audit is recorded at
  the final candidate revision.
-/
import Shufflemath

open scoped BigOperators
open Shufflemath Shufflemath.FiniteDeck Shufflemath.BernoulliLaplaceGeneral
open Shufflemath.FiniteDeck.MixedOptimizer

namespace FinalTypedConsumer

/-! ## Independent reference definitions (verbatim from ConsumerDraft.lean) -/

def refDegree (p : ExchangeAdmissible) : Nat :=
  min (min p.m (p.N - p.m)) (min p.r (p.N - p.r))

noncomputable def refMode (p : ExchangeAdmissible) (j : Nat) : BLState p.N p.m p.r → Rat :=
  if hj : j ≤ p.r then
    if hjN : p.r + j ≤ p.N then
      applyFn (uniformCountFiberMembership p)
        (fun S : Membership p.N p.m => signedMode p.N p.r j p.hrN hj hjN S.1)
    else fun _ => 0
  else fun _ => 0

def refRho (p : ExchangeAdmissible) : Rat :=
  (List.range (refDegree p)).foldl
    (fun a j => max a |blEigenvalue p.N p.m p.k (j + 1)|) 0

/-! ## The reference degree is exactly the production mode degree -/

theorem refDegree_eq_modeDegree (p : ExchangeAdmissible) :
    refDegree p = blModeDegree p := rfl

/-- `refDegree p ≤ p.r` (the min is taken over a term bounded by `r`). -/
theorem refDegree_le_r (p : ExchangeAdmissible) : refDegree p ≤ p.r :=
  le_trans (min_le_right _ _) (min_le_left _ _)

/-- `refDegree p ≤ p.N - p.r`. -/
theorem refDegree_le_Nr (p : ExchangeAdmissible) : refDegree p ≤ p.N - p.r :=
  le_trans (min_le_right _ _) (min_le_right _ _)

/-! ## `refMode` coincides with the production projected mode on its range -/

theorem refMode_eq_projectedMode (p : ExchangeAdmissible) (j : Nat)
    (hjr : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    refMode p j = blProjectedMode p j hjr hjN := by
  simp only [refMode, dite_eq_left hjr, dite_eq_left hjN, blProjectedMode]

/-! ## Proof irrelevance for the projected-mode proof arguments

  `blProjectedMode` takes proofs `j ≤ p.r` and `p.r + j ≤ p.N` as arguments.
  Any two proofs of the same proposition are equal, so the projected mode does
  not depend on which admissibility proofs are supplied.  This is the bridge
  that identifies the internal proofs stored in `blProjectedModeFamily` with
  the reference proofs. -/

theorem blProjectedMode_proof_irrel (p : ExchangeAdmissible) (j : Nat)
    (a₁ a₂ : j ≤ p.r) (b₁ b₂ : p.r + j ≤ p.N) :
    blProjectedMode p j a₁ b₁ = blProjectedMode p j a₂ b₂ := by
  rw [Subsingleton.elim a₁ a₂, Subsingleton.elim b₁ b₂]

/-! ## Family equality with the independent reference mode -/

theorem family_eq_refMode (p : ExchangeAdmissible) (j : Fin (refDegree p + 1)) :
    blProjectedModeFamily p j = refMode p j.val := by
  have hjr : j.val ≤ p.r :=
    le_trans (Nat.le_of_lt_succ j.isLt) (refDegree_le_r p)
  have hjN : p.r + j.val ≤ p.N := by
    have h1 : j.val ≤ refDegree p := Nat.le_of_lt_succ j.isLt
    have h2 : refDegree p ≤ p.N - p.r := refDegree_le_Nr p
    have hrN : p.r ≤ p.N := p.hrN
    omega
  -- The family is the projected mode at its internal admissibility proofs;
  -- by proof irrelevance those are the reference proofs `hjr`/`hjN`.
  have hfam : blProjectedModeFamily p j = blProjectedMode p j.val hjr hjN :=
    blProjectedMode_proof_irrel p j.val _ _ _ _
  rw [hfam, refMode_eq_projectedMode p j.val hjr hjN]

/-! ## List-fold reference radius = Finset-fold production spectral radius

  Both folds compute `max_{1 ≤ i ≤ d} |blEigenvalue N m k i|`: `refRho` folds
  `|λ_{j+1}|` over `j ∈ List.range d`, and `blSpectralRadius` folds `|λ_i|`
  over `i ∈ Finset.Ico 1 (d+1)`.  The two enumerations agree by induction on
  the degree: `range (d+1) = range d ++ [d]` matches
  `Ico 1 (d+2) = insert (d+1) (Ico 1 (d+1))`, and both adjoin `|λ_{d+1}|`
  under `max`.  (The empty degree gives `0` on both sides.) -/

theorem fold_range_eq_fold_Ico (g : Nat → Rat) :
    ∀ d : Nat,
      (List.range d).foldl (fun a j => max a (g (j + 1))) 0
        = Finset.fold max 0 g (Finset.Ico 1 (d + 1)) := by
  intro d
  induction d with
  | zero =>
      have hE : Finset.Ico 1 (0 + 1) = (∅ : Finset Nat) := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_Ico] at hi
        omega
      rw [hE, Finset.fold_empty, List.range_zero, List.foldl_nil]
  | succ d ih =>
      have hstep : (List.range (d + 1)).foldl (fun a j => max a (g (j + 1))) 0
          = max ((List.range d).foldl (fun a j => max a (g (j + 1))) 0) (g (d + 1)) := by
        rw [show List.range (d + 1) = List.range d ++ [d] from List.range_succ,
          List.foldl_append]
        simp only [List.foldl_cons, List.foldl_nil]
      have hico : Finset.fold max 0 g (Finset.Ico 1 (d + 1 + 1))
          = max (g (d + 1)) (Finset.fold max 0 g (Finset.Ico 1 (d + 1))) := by
        have hmem : d + 1 ∉ Finset.Ico 1 (d + 1) := by
          rw [Finset.mem_Ico]
          omega
        have hIco : Finset.Ico 1 (d + 1 + 1)
            = Insert.insert (d + 1) (Finset.Ico 1 (d + 1)) := by
          ext i
          rw [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco, Finset.fold_insert hmem]
      rw [ih] at hstep
      exact hstep.trans
        ((max_comm (Finset.fold max 0 g (Finset.Ico 1 (d + 1))) (g (d + 1))).trans
          hico.symm)

theorem refRho_eq_spectralRadius (p : ExchangeAdmissible) :
    refRho p = blSpectralRadius p :=
  fold_range_eq_fold_Ico (fun i => |blEigenvalue p.N p.m p.k i|) (refDegree p)

/-! ## §5 core propositions, stated against the production exports -/

/-- Macro eigenfunction identity at a projected mode (production form). -/
theorem projected_mode (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ p.r) (hjN : p.r + j ≤ p.N) :
    applyFn (blExchangeKernel p) (blProjectedMode p j hj hjN) =
      fun x => blEigenvalue p.N p.m p.k j * blProjectedMode p j hj hjN x :=
  blProjectedMode_eigen p j hj hjN

/-- The same identity at the independent reference mode. -/
theorem projected_mode_refMode (p : ExchangeAdmissible) (j : Nat)
    (hj : j ≤ refDegree p) :
    applyFn (blExchangeKernel p) (refMode p j) =
      fun x => blEigenvalue p.N p.m p.k j * refMode p j x := by
  have hjr : j ≤ p.r := le_trans hj (refDegree_le_r p)
  have hjN : p.r + j ≤ p.N := by
    have h2 : refDegree p ≤ p.N - p.r := refDegree_le_Nr p
    have hrN : p.r ≤ p.N := p.hrN
    omega
  rw [refMode_eq_projectedMode p j hjr hjN]
  exact blProjectedMode_eigen p j hjr hjN

/-- The actual basis: `blProjectedModeBasis` is a `Basis` whose vectors are
  the projected-mode family, which is the independent reference mode.  The
  index type is the basis's own `Fin (d+1)`; `refDegree p = blModeDegree p`
  is that same `d`, by `refDegree_eq_modeDegree`. -/
theorem complete_basis (p : ExchangeAdmissible) :
    ∃ b : Module.Basis (Fin (min (min p.m (p.N - p.m)) (min p.r (p.N - p.r)) + 1))
        Rat (BLState p.N p.m p.r → Rat),
      ∀ j x, (b j : BLState p.N p.m p.r → Rat) x = refMode p j.val x := by
  refine ⟨blProjectedModeBasis p, ?_⟩
  intro j x
  have hcoe : (blProjectedModeBasis p j : BLState p.N p.m p.r → Rat)
      = blProjectedModeFamily p j := by
    simp only [blProjectedModeBasis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rw [hcoe, family_eq_refMode p j]

/-- Point-start exact TV upper bound (production spectral radius). -/
theorem actual_point_start_upper (p : ExchangeAdmissible)
    (x : BLState p.N p.m p.r) (t : Nat) :
    4 * (Dist.tv (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x))
        (blStationaryDist p)) ^ 2 ≤
      blSpectralRadius p ^ (2 * t) * (1 / Dist.mass (blStationaryDist p) x - 1) :=
  blProjectedMode_tv_sq_le p x t

/-- Worst-start exact TV lower bound (production spectral radius). -/
theorem actual_worst_start_lower (p : ExchangeAdmissible)
    (hd : 1 ≤ blModeDegree p) (t : Nat) :
    ∃ x : BLState p.N p.m p.r,
      blSpectralRadius p ^ t / 2 ≤
        Dist.tv (FiniteKernel.run (blExchangeKernel p) t (Dist.pointMass x))
          (blStationaryDist p) :=
  blProjectedMode_worst_tv_ge p hd t

/-- R1 fiber-cut-reset correspondence (production `fiber_cut_reset`):
  `(U;D);H = Q;U` for an arbitrary partition and cut pick. -/
theorem cut_singleton {N p : Nat} (P : Fin p → Finset (Fin N))
    (hP : IsPartition P) (c : CutPick P) :
    FiniteKernel.comp (FiniteKernel.comp (fiberLawKernel P hP) (cutPickSwapKernel P hP c))
      (sourceIdealResetKernel P hP) =
    FiniteKernel.comp (cutPickExchKernel P hP c) (fiberLawKernel P hP) :=
  fiber_cut_reset P hP c

/-- All-start literal-list mixed physical soundness (99-card production
  domain): for every legal candidate and every start deck, the executed
  physical operation list drives the deck to within the certified budget of
  uniform, in exact total variation. -/
theorem mixed_actual_list_sound (c : MixedCandidate)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 49) (start : FiniteDeck.Deck 99) :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass start)
        (ProtocolCertificate.kernelOfCosted
          (mixedPhysicalList c (fun k hk => (hlegal k hk).2))))
      (GSR.uniformDist (FiniteDeck.Deck 99)) ≤ mixedCertifiedBudget c :=
  mixedPhysicalList_sound_allStarts c
    (fun k hk => (hlegal k hk).2)
    (fun k hk => by
      have h1 := (hlegal k hk).1
      have h2 := (hlegal k hk).2
      omega)
    start

/-- All-start literal-list mixed unit cost: the literal protocol's total cost
  is exactly the production unit cost of the candidate. -/
theorem mixed_actual_list_cost (c : MixedCandidate)
    (hlegal : ∀ k ∈ c.seq, 0 < k ∧ k ≤ 49) :
    CostedKernel.protocolCost
      (mixedPhysicalList c (fun k hk => (hlegal k hk).2)) = (mixedCostProd c : Rat) :=
  mixedPhysicalList_cost c (fun k hk => (hlegal k hk).2)

/-- Weighted selection: the production weighted optimizer returns a feasible
  candidate minimizing the declared weighted cost, with TV < 1/1000 and the
  weighted-cost protocol at exactly the declared weighted cost. -/
theorem weighted_selection (w : WeightedCost) :
    ∃ (y : MixedCandidate) (hmem : y ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23),
      gBest (mixedWeightedBetter w) mixedFeasibleProd
          (mixedDomain 4 [24, 25, 26] 16 23 16 23) = some y ∧
      mixedFeasibleProd y ∧
      (∀ b, b ∈ mixedDomain 4 [24, 25, 26] 16 23 16 23 →
        mixedFeasibleProd b → mixedWeightedCost w y ≤ mixedWeightedCost w b) ∧
      (∀ d : FiniteDeck.Deck 99,
        Dist.tv (FiniteKernel.apply (Dist.pointMass d)
            (ProtocolCertificate.kernelOfCosted
              (mixedPhysicalListW w y (mixedProdSeq_le_49 y hmem))))
          (GSR.uniformDist (FiniteDeck.Deck 99)) < 1 / 1000
        ∧ CostedKernel.protocolCost
            (mixedPhysicalListW w y (mixedProdSeq_le_49 y hmem)) = mixedWeightedCost w y) :=
  gBest_weighted_selected w

/-! ## Named radius pins -/

theorem radius_pin_eight :
    blSpectralRadius
      (ExchangeAdmissible.mk 8 4 4 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) = 1 / 6 :=
  blSpectralRadius_eight_pin

theorem radius_pin_commander :
    blSpectralRadius
      (ExchangeAdmissible.mk 99 50 50 25 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) = 1 / 98 :=
  blSpectralRadius_commander_pin

/-! ## Arbitrary-pile positive control (§3b six-card witness) -/

/-- The arbitrary-pile lift positive control: the literal six-card physical
  protocol drives the deck to within `3/16384 + histTV/2` of uniform, where
  `histTV` is the exact histogram certificate (the oracle log evaluates the
  half-sum to `8191/11796480`, giving the conservative budget
  `10351/11796480 < 1/1000`). -/
theorem arbitrary_pile_positive_control :
    Dist.tv
      (FiniteKernel.apply (Dist.pointMass wA0)
        (ProtocolCertificate.kernelOfCosted wproto))
      (GSR.uniformDist (FiniteDeck.Deck 6)) ≤
    (3 / 16384 : Rat) + (1 / 2 : Rat) * Finset.sum Finset.univ
      (fun x : wObs =>
        |tableProb (execTableLaw wsteps [(wT0, 1)]) x -
          ((∏ i : Fin 3, Nat.factorial (wnB i) : Rat) *
            (∏ j : Fin 3, Nat.factorial ((colorPartition wcolor j).card) : Rat) /
          ((Nat.factorial 6 : Rat) * ∏ z : Fin 3 × Fin 3,
            Nat.factorial (tableOf x z.1 z.2) : Rat))|) :=
  witness3b_deck_certificate

/-! ## Axiom audit (recorded at the final candidate revision) -/

#print axioms refDegree_eq_modeDegree
#print axioms refMode_eq_projectedMode
#print axioms blProjectedMode_proof_irrel
#print axioms family_eq_refMode
#print axioms fold_range_eq_fold_Ico
#print axioms refRho_eq_spectralRadius
#print axioms projected_mode
#print axioms projected_mode_refMode
#print axioms complete_basis
#print axioms actual_point_start_upper
#print axioms actual_worst_start_lower
#print axioms cut_singleton
#print axioms mixed_actual_list_sound
#print axioms mixed_actual_list_cost
#print axioms weighted_selection
#print axioms radius_pin_eight
#print axioms radius_pin_commander
#print axioms arbitrary_pile_positive_control

end FinalTypedConsumer