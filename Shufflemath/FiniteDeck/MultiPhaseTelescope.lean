module

public import Shufflemath.FiniteDeck.PreResetProjection
public import Shufflemath.Dobrushin

@[expose] public section

/-!
# Multi-phase projected pre-cut telescope (L5)

The L5 remaining piece: the F.1 single-phase projected pre-cut identity
(`postResetWithLaw_tv_eq_preResetDestAllocLaw_tv`) chained across a series
of phases `F₁;D₁;H_{Q₁}, …, Fₜ;Dₜ;H_{Qₜ}` versus the ideal counterpart
`H₁;D₁;H_{Q₁}, …, Hₜ;Dₜ;H_{Qₜ}`.

The telescope marches from the last phase to the first (triangle inequality
over the intermediate "first `s` phases ideal, rest finite" laws). At each
step the suffix `s+1..t` is shared between the two laws, so it contracts
(`dobrushin_contraction` + `dobrushinCoeff_le_one`), leaving only the
destination-allocation TV of phase `s` against its ideal counterpart — the
F.1 identity at an arbitrary shared prefix law.

This is an unconditional structural bound — it does not need the local
phases to preserve source pile membership (that condition is needed for the
interpretation of the F.1 identity as a *physical* pre-cut phase, not for the
identity itself). It also does not assume adaptively-chosen suffixes: later
actions must not read within-pile order, which the bound respects because the
shared suffix is kernel-applied to a common law and contracts.

The **actual finite schedule** (`actualPhaseKernel` / `actualProtocolKernel` —
finite kernel followed by the deterministic cut, no ideal fiber law inserted)
and its projection lower bound (`actualProtocol_tv_ge_projection`) live in the
same file as the physical-direction anchor for guide §3.2/§3.3: the telescope
bounds above compare the ideal-reset path to its counterpart, while the actual
path carries the same projection lower bound with the supplied kernels.  The
actual-schedule upper bounds (triangle over the actual finite phases) are now
landed, at both coarse and projection-only sharpness, below.

The physical phase composition laws are also landed: `actualPhaseKernel_map`
(mapping the actual phase's output through an observation equals mapping the
kernel law through the composed `cut; observe`) and `actualProtocol_apply_cons`
(the law of the actual protocol on a nonempty phase list is the prefix phase
law composed with the remaining actual protocol) — the per-phase composition
the §3.2/§3.3 physical telescope peels off phase-by-phase.

The coarse full-order actual-schedule telescope (guide §3.3's fallback) is
landed as `actualProtocol_tv_le_telescopeBound`: the TV between the actual
protocol and the ideal reference is at most the sum of the per-phase full TV
charges (`actualPhaseTV`), each evaluated with the ideal prefix law
(`actualTelescopeBound`) — the same triangle + Dobrushin-contraction
structure as `protocol_tv_le_telescopeBound`, with the actual phase kernel
in place of the ideal-reset kernel.

The sharper projection-only bound (guide §3.3, the routing-partition projection
for non-final rounds) is landed as
`actualProtocol_tv_le_projectedTelescopeBound`: every non-final phase is
charged at the allocation level, through the NEXT phase's source partition, at
the actual prefix laws (`actualProjectedCharge`); only the final phase carries
its full full-order charge.  The proof peels phase 1 by the triangle
inequality, recurses on the tail at the actual prefix law, and bounds the
phase-1 difference through the IDEAL tail: `idealPreResetKernel` has rows
constant on source-allocation fibers, so the ideal tail factors through the
first phase's source observation, and one Dobrushin contraction (coefficient
≤ 1) turns the tail difference into the observed allocation TV.
-/

namespace Shufflemath.FiniteDeck

open Classical

variable {N : Nat}

/-- A single deterministic "phase" of a multi-phase pre-cut protocol: the
source partition (the piles the finite kernel acts on), the destination
partition, and the deterministic cut. The per-phase kernel (finite or
ideal) is supplied at the protocol level. -/
structure LocalPhase (N : Nat) where
  p : Nat
  P : Fin p → Finset (Fin N)
  hP : IsPartition P
  q : Nat
  Q : Fin q → Finset (Fin N)
  hQ : IsPartition Q
  D : Deck N

namespace LocalPhase

variable {N : Nat}

/-- The destination-allocation map for a phase: the destination partition
applied after the deterministic cut. -/
noncomputable def destMap (ph : LocalPhase N) : Deck N →
    Allocation N ph.q (fun j => (ph.Q j).card) :=
  fun e => obsAlloc ph.Q ph.hQ (ph.D.trans e)

/-- The single-phase kernel: apply the per-phase kernel `K`, cut by `D`, and
apply the ideal destination fiber law. The cut and the destination
observation are one deterministic map (the cut is applied, then the
destination observation of the cut deck); the fiber law is applied to the
coarse allocation. -/
noncomputable def kernel (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N)) :
    FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp K
    (FiniteKernel.comp
      (FiniteKernel.deterministic
        (fun e => obsAlloc ph.Q ph.hQ (ph.D.trans e)))
      (FiberDisintegration.fiberLaw
        (obsAlloc ph.Q ph.hQ) (obsAlloc_surj ph.Q ph.hQ)))

/-- The destination-allocation law at a phase starting from a shared law `μ`. -/
noncomputable def destAllocLaw (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) : Dist (Allocation N ph.q (fun j => (ph.Q j).card)) :=
  (FiniteKernel.apply μ K).map (destMap ph)

/-- The projected pre-cut error at a phase: the allocation-level TV between
the finite-kernel and the ideal-kernel versions of the phase. -/
noncomputable def projectedError (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) : Rat :=
  Dist.tv
    (destAllocLaw ph K μ)
    (destAllocLaw ph (idealPreResetKernel ph.P ph.hP) μ)

end LocalPhase

/-- The protocol kernel for a list of phases and matching kernels: phases are
applied in order; the `ideal` flag selects the ideal pre-reset kernel for
every phase (`true`) or the supplied finite kernel (`false`). Length mismatches
fall back to the identity (a convenience, never used with a mismatching list in
the theorems). -/
noncomputable def protocolKernel : List (LocalPhase N) →
    List (FiniteKernel (Deck N) (Deck N)) → Bool → FiniteKernel (Deck N) (Deck N)
  | [], [], _ => FiniteKernel.identity
  | ph :: rest, _K :: restK, true =>
      FiniteKernel.comp
        (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))
        (protocolKernel rest restK true)
  | ph :: rest, K :: restK, false =>
      FiniteKernel.comp
        (LocalPhase.kernel ph K)
        (protocolKernel rest restK false)
  | _, _, _ => FiniteKernel.identity

/-- The full (finite) protocol from `μ`: all phases use the supplied kernels. -/
noncomputable def finiteProtocolKernel (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) : FiniteKernel (Deck N) (Deck N) :=
  protocolKernel phis Fs false

/-- The full (ideal) protocol from `μ`: all phases use the ideal pre-reset kernel. -/
noncomputable def idealProtocolKernel (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) : FiniteKernel (Deck N) (Deck N) :=
  protocolKernel phis Fs true

/-- The destination-allocation law at a phase followed by the ideal fiber law:
the post-reset law for a shared prefix law. -/
noncomputable def postResetLawOf (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) : Dist (Deck N) :=
  FiniteKernel.apply (LocalPhase.destAllocLaw ph K μ)
    (FiberDisintegration.fiberLaw (obsAlloc ph.Q ph.hQ) (obsAlloc_surj ph.Q ph.hQ))

/-- The F.1 identity for a shared prefix law: the phase post-reset TV is
exactly the destination-allocation TV. (The `fiber-lift` isometry, applied
with the destination observation.) -/
theorem phaseKernel_tv_eq_projectedError (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (LocalPhase.kernel ph K))
      (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))
      = LocalPhase.projectedError ph K μ := by
  classical
  have h : ∀ K' : FiniteKernel (Deck N) (Deck N),
      FiniteKernel.apply μ (LocalPhase.kernel ph K') =
        postResetLawOf ph K' μ := by
    intro K'
    unfold LocalPhase.kernel postResetLawOf LocalPhase.destAllocLaw
    simp only [← FiniteKernel.apply_comp, FiniteKernel.apply_deterministic_eq_map]
    rfl
  rw [h K, h (idealPreResetKernel ph.P ph.hP)]
  unfold postResetLawOf LocalPhase.projectedError
  exact FiberDisintegration.tv_fiber_lift (obsAlloc ph.Q ph.hQ)
    (obsAlloc_surj ph.Q ph.hQ) _ _

/-- The projected error is a sufficient bound for the full pre-cut TV at the
shared prefix law: push the two full pre-cut laws through the
deterministic cut-then-observe map and contract. -/
theorem projectedError_le_fullPreReset_tv (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) :
    LocalPhase.projectedError ph K μ ≤
      Dist.tv (FiniteKernel.apply μ K)
        (FiniteKernel.apply μ (idealPreResetKernel ph.P ph.hP)) := by
  unfold LocalPhase.projectedError LocalPhase.destAllocLaw
  exact Dist.tv_map_contraction _ _ _

/-- The telescope bound: the sum of per-phase projected errors, with the
shared prefix law of each phase taken to be the ideal prefix before it. -/
noncomputable def telescopeBound (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) (μ : Dist (Deck N)) : Rat :=
  match phis, Fs with
  | [], [] => 0
  | ph :: rest, K :: restK =>
      LocalPhase.projectedError ph K μ +
        telescopeBound rest restK
          (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))
  | _, _ => 0

/-- **Multi-phase projected pre-cut telescope** (L5): the TV between the
finite and the ideal protocol over a list of phases is at most the sum of
the per-phase projected errors, each evaluated with the ideal prefix law.

Proved by the triangle decomposition from the last phase to the first: at
step `s` the suffix `s+1..t` is shared between the two laws, so it contracts
(`dobrushin_contraction` + `dobrushinCoeff_le_one`), and the remaining
single-phase difference is exactly the F.1 projected destination-allocation
TV. -/
theorem protocol_tv_le_telescopeBound
    (phis : List (LocalPhase N)) (Fs : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) (hlen : phis.length = Fs.length) :
    Dist.tv (FiniteKernel.apply μ (finiteProtocolKernel phis Fs))
      (FiniteKernel.apply μ (idealProtocolKernel phis Fs))
      ≤ telescopeBound phis Fs μ := by
  induction phis generalizing Fs μ with
  | nil =>
    cases Fs with
    | nil =>
      simp [finiteProtocolKernel, idealProtocolKernel, protocolKernel,
        telescopeBound]
    | cons x xs =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons ph rest ih =>
    cases Fs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons K restK =>
      have hlen' : rest.length = restK.length := by
        have h := hlen
        simp only [List.length_cons] at h
        omega
      have hF : FiniteKernel.apply μ (finiteProtocolKernel (ph :: rest) (K :: restK)) =
          FiniteKernel.apply
            (FiniteKernel.apply μ (LocalPhase.kernel ph K))
            (protocolKernel rest restK false) := by
        simp only [finiteProtocolKernel, protocolKernel]
        rw [(FiniteKernel.apply_comp μ _ _).symm]
      have hI : FiniteKernel.apply μ (idealProtocolKernel (ph :: rest) (K :: restK)) =
          FiniteKernel.apply
            (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))
            (protocolKernel rest restK true) := by
        simp only [idealProtocolKernel, protocolKernel]
        rw [(FiniteKernel.apply_comp μ _ _).symm]
      -- ~ finite prefix law and ideal prefix law as named abbreviations.
      set K_fin : FiniteKernel (Deck N) (Deck N) := LocalPhase.kernel ph K with hK_fin
      set K_ideal : FiniteKernel (Deck N) (Deck N) :=
        LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP) with hK_ideal
      have h_id := phaseKernel_tv_eq_projectedError ph K μ
      have h_contract : Dist.tv
          (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (protocolKernel rest restK false))
          (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK false))
          ≤ LocalPhase.projectedError ph K μ := by
        have hcon := Dobrushin.dobrushin_contraction (protocolKernel rest restK false)
          (FiniteKernel.apply μ K_fin) (FiniteKernel.apply μ K_ideal)
        have h1 : Dobrushin.dobrushinCoeff (protocolKernel rest restK false) ≤ 1 :=
          Dobrushin.dobrushinCoeff_le_one _
        have h2 : Dist.tv (FiniteKernel.apply μ K_fin)
              (FiniteKernel.apply μ K_ideal) ≥ 0 := Dist.tv_nonneg _ _
        calc Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_fin)
                (protocolKernel rest restK false))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal)
                (protocolKernel rest restK false))
            ≤ Dobrushin.dobrushinCoeff (protocolKernel rest restK false) *
                Dist.tv (FiniteKernel.apply μ K_fin)
                  (FiniteKernel.apply μ K_ideal) := hcon
          _ ≤ 1 * Dist.tv (FiniteKernel.apply μ K_fin)
                (FiniteKernel.apply μ K_ideal) := by
            apply mul_le_mul_of_nonneg_right h1 h2
          _ = Dist.tv (FiniteKernel.apply μ K_fin)
                (FiniteKernel.apply μ K_ideal) := by ring
          _ = LocalPhase.projectedError ph K μ := h_id
      -- The right-hand term is the remainder telescope (start law = ideal phase-1 law).
      have h_bound := ih restK
        (FiniteKernel.apply μ K_ideal) hlen'
      rw [hF, hI]
      have h_tri := Dist.tv_triangle
        (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (protocolKernel rest restK false))
        (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK false))
        (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true))
      calc Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (protocolKernel rest restK false))
            (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true))
          ≤ Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (protocolKernel rest restK false))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK false))
            + Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK false))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true)) :=
            h_tri
        _ ≤ LocalPhase.projectedError ph K μ
            + telescopeBound rest restK
              (FiniteKernel.apply μ K_ideal) := by
            apply add_le_add h_contract h_bound
        _ = telescopeBound (ph :: rest) (K :: restK) μ := rfl

/-! ### The actual finite schedule (guide §3.2)

The **actual** finite schedule: each phase composes the supplied finite kernel
with the deterministic cut — **no ideal destination fiber law is inserted** at
any phase boundary.  This is the physical schedule `F₁;D₁;F₂;D₂;…`, distinct
from the ideal-reset path (`protocolKernel … true`) used by the telescope
bounds above.  The projection lower bound for the actual schedule is the
data-processing bound through the final phase's destination-allocation
observation, the same argument as `finiteProtocol_tv_ge_projection` with
the actual kernel in place of the ideal-reset kernel. -/

/-- The actual phase kernel: the finite kernel, then the deterministic cut —
**no** ideal fiber law. -/
noncomputable def actualPhaseKernel (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) : FiniteKernel (Deck N) (Deck N) :=
  FiniteKernel.comp K
    (FiniteKernel.deterministic (fun e => ph.D.trans e))

/-- The actual finite protocol over a list of phases: each phase applies its
supplied finite kernel followed by the deterministic cut, with no ideal
destination fiber law — the composition is in order, first phase first.
Length mismatches fall back to the identity (never used in theorems). -/
noncomputable def actualProtocolKernel (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) : FiniteKernel (Deck N) (Deck N) :=
  match phis, Fs with
  | [], [] => FiniteKernel.identity
  | ph :: rest, K :: restK =>
      FiniteKernel.comp (actualPhaseKernel ph K)
        (actualProtocolKernel rest restK)
  | _, _ => FiniteKernel.identity

/-- **Actual-schedule projection lower bound.**  For any nonempty phase list,
the actual finite protocol's TV from the uniform deck is at least the TV of
its final destination-allocation projection: data processing through the final
phase's destination-allocation observation.  This holds for arbitrary start
laws — the projection comparison is kernel-agnostic, only the final phase's
cut and partitions matter. -/
theorem actualProtocol_tv_ge_projection
    (phis : List (LocalPhase N)) (Fs : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) (hne : phis ≠ []) :
    Dist.tv ((FiniteKernel.apply μ (actualProtocolKernel phis Fs)).map
        (obsAlloc (phis.getLast hne).Q (phis.getLast hne).hQ))
      (uniformAlloc (sum_card_isPartition (phis.getLast hne).Q (phis.getLast hne).hQ))
      ≤ Dist.tv (FiniteKernel.apply μ (actualProtocolKernel phis Fs))
        (GSR.uniformDist (Deck N)) := by
  set ph := phis.getLast hne with hph
  have h1 := Dist.tv_map_contraction
    (FiniteKernel.apply μ (actualProtocolKernel phis Fs))
    (GSR.uniformDist (Deck N))
    (obsAlloc ph.Q ph.hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition ph.Q ph.hQ] at h1
  exact h1

/-! ### The general deterministic multi-cut schedule — projection lower bound (D.4)

For an arbitrary nonempty phase list — a general deterministic multi-cut
schedule `F₁;D₁;H_{Q₁}, …, Fₜ;Dₜ;H_{Qₜ}` with per-phase partitions,
deterministic cuts and finite kernels — the finite protocol's TV from the
uniform deck is at least the TV of its final destination-allocation
projection to the uniform allocation law: data processing through the final
phase's destination-allocation observation.  This is the multi-phase
analogue of the single-cut `finiteActualLaw_tv_ge_projection`, holding for
arbitrary phase lists and arbitrary start laws. -/

theorem finiteProtocol_tv_ge_projection
    (phis : List (LocalPhase N)) (Fs : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) (hne : phis ≠ []) :
    Dist.tv ((FiniteKernel.apply μ (finiteProtocolKernel phis Fs)).map
        (obsAlloc (phis.getLast hne).Q (phis.getLast hne).hQ))
      (uniformAlloc (sum_card_isPartition (phis.getLast hne).Q (phis.getLast hne).hQ))
      ≤ Dist.tv (FiniteKernel.apply μ (finiteProtocolKernel phis Fs)) (GSR.uniformDist (Deck N)) := by
  set ph := phis.getLast hne with hph
  have h1 := Dist.tv_map_contraction
    (FiniteKernel.apply μ (finiteProtocolKernel phis Fs))
    (GSR.uniformDist (Deck N))
    (obsAlloc ph.Q ph.hQ)
  rw [uniformDeck_pushforward_eq_uniformAlloc_isPartition ph.Q ph.hQ] at h1
  exact h1


/-! ### Actual-schedule composition laws (§3.2 physical composition)

The actual phase kernel is a composition `comp K (deterministic cut)`, so
mapping its output through an observation `g` equals mapping the kernel law
through the composed `cut; observe` — the physical composition that lets the
actual schedule be reasoned about phase-by-phase. -/

/-- **Actual phase, output composition** (§3.2 physical step): mapping the
output of the actual phase kernel `comp K (deterministic cut)` through an
observation `g` equals mapping the finite kernel law through the composed
`cut; observe`. -/
theorem actualPhaseKernel_map
    {β : Type*} (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) (g : Deck N → β) :
    (FiniteKernel.apply μ (actualPhaseKernel ph K)).map g =
      (FiniteKernel.apply μ K).map (fun e => g (ph.D.trans e)) := by
  unfold actualPhaseKernel
  rw [(FiniteKernel.apply_comp _ _ _).symm,
      FiniteKernel.apply_deterministic_eq_map,
      Convexity.StdSimplex.map_map]

/-- **Actual protocol, cons composition** (§3.2): the law of the actual
protocol on a nonempty phase list is the prefix phase law composed with the
remaining actual protocol — the physical composition law. -/
theorem actualProtocol_apply_cons
    (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (rest : List (LocalPhase N)) (restK : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) :
    FiniteKernel.apply μ (actualProtocolKernel (ph :: rest) (K :: restK)) =
      FiniteKernel.apply
        (FiniteKernel.apply μ (actualPhaseKernel ph K))
        (actualProtocolKernel rest restK) := by
  show FiniteKernel.apply μ
      ((actualPhaseKernel ph K).comp (actualProtocolKernel rest restK)) = _
  rw [(FiniteKernel.apply_comp _ _ _).symm]

/-- **Actual-phase destination allocation** (§3.3 groundwork): the destination
allocation law of the actual phase kernel equals the `destMap` composition of
the finite kernel law — the same observation the F.1 identity uses.  This is
the composition bridge the sharper §3.3 projection-only charge would need;
no fibre law is inserted, so this is data-processing, not an equality of
full-order TVs. -/
theorem actualPhaseKernel_destAlloc
    (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) :
    (FiniteKernel.apply μ (actualPhaseKernel ph K)).map (obsAlloc ph.Q ph.hQ) =
      LocalPhase.destAllocLaw ph K μ := by
  rw [actualPhaseKernel_map]
  rfl

/-! ### Actual-schedule telescope (§3.3, coarse full-order bound)

The **coarse full-order bound** for the actual schedule (guide §3.3's
fallback): TV between the actual protocol and the ideal reference is at most
the sum of the per-phase *full* TV charges, each evaluated with the ideal
prefix law.  Proved by the same triangle decomposition as
`protocol_tv_le_telescopeBound`: the suffix is the shared actual kernel
(both sides apply the identical actual kernel chain), so it contracts under
the Dobrushin coefficient; the phase-1 difference is the full TV between the
actual phase kernel and the ideal reference kernel.  The sharper
projection-only bound (earlier phases charged the allocation-level TV) would
require the tail protocol to be allocation-determined (the routing-partition
projection of guide §3.3); the termwise comparison
`actualProjectedError_le_actualPhaseTV` is proved below, but the summed
sharper bound remains open. -/

/-- The coarse per-phase full-TV charge for the actual schedule. -/
noncomputable def actualPhaseTV (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) : Rat :=
  Dist.tv
    (FiniteKernel.apply μ (actualPhaseKernel ph K))
    (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))

/-- The coarse full-order actual-schedule telescope bound: the sum of the
per-phase full TVs, each evaluated with the ideal prefix law (the start law
entering each suffix). -/
noncomputable def actualTelescopeBound (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) (μ : Dist (Deck N)) : Rat :=
  match phis, Fs with
  | [], [] => 0
  | ph :: rest, K :: restK =>
      actualPhaseTV ph K μ +
        actualTelescopeBound rest restK
          (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))
  | _, _ => 0

/-- **Actual-schedule telescope**: the TV between the actual finite protocol
and the ideal reference is at most the sum of the per-phase full TVs, each
evaluated with the ideal prefix law. -/
theorem actualProtocol_tv_le_telescopeBound
    (phis : List (LocalPhase N)) (Fs : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) (hlen : phis.length = Fs.length) :
    Dist.tv (FiniteKernel.apply μ (actualProtocolKernel phis Fs))
      (FiniteKernel.apply μ (idealProtocolKernel phis Fs))
      ≤ actualTelescopeBound phis Fs μ := by
  classical
  induction phis generalizing Fs μ with
  | nil =>
    cases Fs with
    | nil =>
      simp [actualProtocolKernel, idealProtocolKernel, protocolKernel,
        actualTelescopeBound]
    | cons x xs =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons ph rest ih =>
    cases Fs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons K restK =>
      have hlen' : rest.length = restK.length := by
        have h := hlen
        simp only [List.length_cons] at h
        omega
      have hF : FiniteKernel.apply μ (actualProtocolKernel (ph :: rest) (K :: restK)) =
          FiniteKernel.apply
            (FiniteKernel.apply μ (actualPhaseKernel ph K))
            (actualProtocolKernel rest restK) := by
        rw [actualProtocol_apply_cons]
      have hI : FiniteKernel.apply μ (idealProtocolKernel (ph :: rest) (K :: restK)) =
          FiniteKernel.apply
            (FiniteKernel.apply μ (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)))
            (protocolKernel rest restK true) := by
        simp only [idealProtocolKernel, protocolKernel]
        rw [(FiniteKernel.apply_comp μ _ _).symm]
      -- finite prefix law and ideal prefix law as named abbreviations.
      set K_fin : FiniteKernel (Deck N) (Deck N) := actualPhaseKernel ph K with hK_fin
      set K_ideal : FiniteKernel (Deck N) (Deck N) :=
        LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP) with hK_ideal
      have h_contract : Dist.tv
          (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (actualProtocolKernel rest restK))
          (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (actualProtocolKernel rest restK))
          ≤ actualPhaseTV ph K μ := by
        have hcon := Dobrushin.dobrushin_contraction (actualProtocolKernel rest restK)
          (FiniteKernel.apply μ K_fin) (FiniteKernel.apply μ K_ideal)
        have h1 : Dobrushin.dobrushinCoeff (actualProtocolKernel rest restK) ≤ 1 :=
          Dobrushin.dobrushinCoeff_le_one _
        have h2 : Dist.tv (FiniteKernel.apply μ K_fin)
              (FiniteKernel.apply μ K_ideal) ≥ 0 := Dist.tv_nonneg _ _
        calc Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_fin)
                (actualProtocolKernel rest restK))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal)
                (actualProtocolKernel rest restK))
            ≤ Dobrushin.dobrushinCoeff (actualProtocolKernel rest restK) *
                Dist.tv (FiniteKernel.apply μ K_fin)
                  (FiniteKernel.apply μ K_ideal) := hcon
          _ ≤ 1 * Dist.tv (FiniteKernel.apply μ K_fin)
                (FiniteKernel.apply μ K_ideal) := by
            apply mul_le_mul_of_nonneg_right h1 h2
          _ = Dist.tv (FiniteKernel.apply μ K_fin)
                (FiniteKernel.apply μ K_ideal) := by ring
          _ = actualPhaseTV ph K μ := rfl
      -- The right-hand term is the remainder telescope (start law = ideal prefix law).
      have h_bound := ih restK
        (FiniteKernel.apply μ K_ideal) hlen'
      rw [hF, hI]
      have h_tri := Dist.tv_triangle
        (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (actualProtocolKernel rest restK))
        (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (actualProtocolKernel rest restK))
        (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true))
      calc Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (actualProtocolKernel rest restK))
            (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true))
          ≤ Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_fin) (actualProtocolKernel rest restK))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (actualProtocolKernel rest restK))
            + Dist.tv
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (actualProtocolKernel rest restK))
              (FiniteKernel.apply (FiniteKernel.apply μ K_ideal) (protocolKernel rest restK true)) :=
            h_tri
        _ ≤ actualPhaseTV ph K μ
            + actualTelescopeBound rest restK
              (FiniteKernel.apply μ K_ideal) := by
            apply add_le_add h_contract h_bound
        _ = actualTelescopeBound (ph :: rest) (K :: restK) μ := rfl

/-! ### Actual-schedule projection-only charge (§3.3, routing-partition projection)

The allocation-level charge for the actual schedule, the termwise comparison
against the coarse full-order charge, and — the main result of this section —
the **summed projection-only bound** `actualProtocol_tv_le_projectedTelescopeBound`:
every NON-final round is charged at the allocation level (observed through the
NEXT phase's source partition — the routing-partition projection of guide §3.3),
and only the final round carries the full full-order charge (the guide's
`δ_final`).  The mechanism: an ideal protocol tail over a nonempty phase list
factors, as a map on input laws, through the first phase's SOURCE allocation
observation (`idealProtocolKernel_cons_apply_factor`), because the ideal
pre-reset kernel's rows are constant on source-allocation fibers; a single
Dobrushin contraction then bounds the tail difference by the observed
allocation-level TV (`idealProtocolKernel_cons_tv_le_map_sourceObs`).

Under the chained routing layout (the next phase's source partition IS this
phase's destination partition, `next.P = ph.Q` with matching indices),
`actualProjectedCharge ph next K μ` is exactly the phase's
`LocalPhase.projectedError`: the actual side rewrites by
`actualPhaseKernel_destAlloc` and the ideal side by
`kernel_map_obsAlloc_eq_destAllocLaw` (the fiber law is a left inverse of the
observation). -/

/-- The actual-schedule projection-only charge: the allocation-level TV
between the actual phase kernel's destination allocation and the ideal
pre-reset kernel's destination allocation, both at the shared prefix law. -/
noncomputable def actualProjectedError (ph : LocalPhase N)
    (K : FiniteKernel (Deck N) (Deck N)) (μ : Dist (Deck N)) : Rat :=
  Dist.tv
    ((FiniteKernel.apply μ (actualPhaseKernel ph K)).map (obsAlloc ph.Q ph.hQ))
    (LocalPhase.destAllocLaw ph (idealPreResetKernel ph.P ph.hP) μ)

/-- The **routing-partition projection charge** of a non-final phase: the
allocation-level TV between the actual and ideal phase outputs at the shared
prefix law, observed through the NEXT phase's source partition.  In the chained
routing layout (`next.P = ph.Q`) this is exactly `LocalPhase.projectedError`. -/
noncomputable def actualProjectedCharge (ph : LocalPhase N)
    (next : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) : Rat :=
  Dist.tv
    ((FiniteKernel.apply μ (actualPhaseKernel ph K)).map (obsAlloc next.P next.hP))
    ((FiniteKernel.apply μ
      (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))).map
      (obsAlloc next.P next.hP))

/-- The **projection-only actual-schedule telescope** (guide §3.3): non-final
phases are charged at the allocation level through the next phase's source
partition, each evaluated with the ACTUAL prefix law entering it; the final
phase carries the full full-order charge `actualPhaseTV` (the guide's
`δ_final` — an empty tail is not allocation-determined). -/
noncomputable def actualProjectedTelescopeBound
    (phis : List (LocalPhase N))
    (Fs : List (FiniteKernel (Deck N) (Deck N))) (μ : Dist (Deck N)) : Rat :=
  match phis, Fs with
  | [], [] => 0
  | [ph], [K] => actualPhaseTV ph K μ
  | ph :: next :: rest, K :: nextK :: restK =>
      actualProjectedCharge ph next K μ +
        actualProjectedTelescopeBound (next :: rest) (nextK :: restK)
          (FiniteKernel.apply μ (actualPhaseKernel ph K))
  | _, _ => 0

/-- The ideal phase kernel, observed through the destination partition, has
allocation law exactly `destAllocLaw`: the kernel applies `K`, then the
deterministic cut-then-observe map, then the ideal fiber law on the
allocation.  The fiber law is a left inverse of the deterministic observation
(`fiberLaw_recovers`), so mapping the observed law back through the fiber
recovers the post-cut allocation law. -/
theorem kernel_map_obsAlloc_eq_destAllocLaw
    (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) :
    (FiniteKernel.apply μ (LocalPhase.kernel ph K)).map (obsAlloc ph.Q ph.hQ) =
      LocalPhase.destAllocLaw ph K μ := by
  -- The cut-then-observe map and the fiber law.
  set f : Deck N → Allocation N ph.q (fun j => (ph.Q j).card) :=
    fun e => obsAlloc ph.Q ph.hQ (ph.D.trans e) with hf_def
  set fiber := FiberDisintegration.fiberLaw (obsAlloc ph.Q ph.hQ)
    (obsAlloc_surj ph.Q ph.hQ) with hfiber_def
  -- fiberLaw_recovers: comp fiber (deterministic obsAlloc) = identity.
  have hrec' : FiniteKernel.comp fiber
      (FiniteKernel.deterministic (obsAlloc ph.Q ph.hQ)) =
      FiniteKernel.identity :=
    FiberDisintegration.fiberLaw_recovers (obsAlloc ph.Q ph.hQ)
      (obsAlloc_surj ph.Q ph.hQ)
  -- kernel = comp K (comp (deterministic f) fiber)  (definitional)
  have hkernel : LocalPhase.kernel ph K =
      FiniteKernel.comp K (FiniteKernel.comp (FiniteKernel.deterministic f) fiber) := rfl
  -- destAllocLaw = (apply μ K).map f  (definitional)
  have hdest : LocalPhase.destAllocLaw ph K μ =
      (FiniteKernel.apply μ K).map f := by
    unfold LocalPhase.destAllocLaw LocalPhase.destMap
    rfl
  -- The fiber-lift isometry on the observed allocation: for ν : Dist Allocation,
  -- map obsAlloc (apply ν fiber) = ν.
  have hstep (ν : Dist (Allocation N ph.q (fun j => (ph.Q j).card))) :
      (FiniteKernel.apply ν fiber).map (obsAlloc ph.Q ph.hQ) = ν := by
    -- apply (apply ν fiber) (det obsAlloc) = apply ν (comp fiber (det obsAlloc))
    have h1 : FiniteKernel.apply (FiniteKernel.apply ν fiber)
        (FiniteKernel.deterministic (obsAlloc ph.Q ph.hQ)) =
        FiniteKernel.apply ν
          (FiniteKernel.comp fiber
            (FiniteKernel.deterministic (obsAlloc ph.Q ph.hQ))) :=
      FiniteKernel.apply_comp ν fiber
        (FiniteKernel.deterministic (obsAlloc ph.Q ph.hQ))
    have h2 : FiniteKernel.apply (FiniteKernel.apply ν fiber)
        (FiniteKernel.deterministic (obsAlloc ph.Q ph.hQ)) = ν := by
      rw [h1, hrec', FiniteKernel.apply_id_left]
    rw [← FiniteKernel.apply_deterministic_eq_map]
    exact h2
  -- The phase law: apply μ (comp K (comp det fiber))
  --   = apply (apply μ K) (comp det fiber)                [apply_comp]
  --   = apply ((apply μ K).map f) fiber                   [apply_comp + det=map]
  have hphase2 : FiniteKernel.apply μ (LocalPhase.kernel ph K) =
      FiniteKernel.apply ((FiniteKernel.apply μ K).map f) fiber := by
    rw [hkernel]
    -- apply μ (comp K (comp det fiber)) = apply (apply μ K) (comp det fiber)
    rw [(FiniteKernel.apply_comp μ K
      (FiniteKernel.comp (FiniteKernel.deterministic f) fiber)).symm]
    -- apply (apply μ K) (comp det fiber)
    --   = apply (apply (apply μ K) det) fiber            [apply_comp backwards]
    rw [(FiniteKernel.apply_comp (FiniteKernel.apply μ K)
      (FiniteKernel.deterministic f) fiber).symm]
    -- apply (apply (apply μ K) det) fiber
    --   = apply ((apply μ K).map f) fiber                [det = map]
    rw [FiniteKernel.apply_deterministic_eq_map]
  rw [hphase2, hdest]
  exact hstep _

/-- The projection-only charge is no larger than the coarse full-order charge:
the destination-allocation observation is a deterministic map, so mapping both
sides of the actual-phase difference through it contracts (data processing). -/
theorem actualProjectedError_le_actualPhaseTV
    (ph : LocalPhase N) (K : FiniteKernel (Deck N) (Deck N))
    (μ : Dist (Deck N)) :
    actualProjectedError ph K μ ≤ actualPhaseTV ph K μ := by
  unfold actualProjectedError actualPhaseTV
  -- The ideal side's destAllocLaw is the observed ideal-phase law.
  have hid : LocalPhase.destAllocLaw ph (idealPreResetKernel ph.P ph.hP) μ =
      (FiniteKernel.apply μ
        (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))).map
        (obsAlloc ph.Q ph.hQ) :=
    (kernel_map_obsAlloc_eq_destAllocLaw ph (idealPreResetKernel ph.P ph.hP) μ).symm
  rw [hid]
  exact Dist.tv_map_contraction _ _ _

/-! ### The routing-partition projection: ideal tails are allocation-determined

The key structural fact behind the summed projection-only bound: the ideal
pre-reset kernel `H_P = idealPreResetKernel P hP` has rows constant on
source-allocation fibers (`H_P e` depends on `e` only through
`obsAlloc P hP e`), so `H_P = comp (deterministic obs) (fiberLaw obs)` and any
ideal protocol tail over a nonempty phase list factors, as a map on input
laws, through the first phase's source-allocation observation.  A single
Dobrushin contraction then bounds the tail's effect on two input laws by the
TV of their observed allocation laws — the projection step of guide §3.3. -/

/-- The ideal pre-reset kernel is the deterministic source observation followed
by the uniform fiber law. -/
theorem idealPreResetKernel_eq_comp_deterministic_fiberLaw
    {p : Nat} (P : Fin p → Finset (Fin N)) (hP : IsPartition P) :
    idealPreResetKernel P hP =
      FiniteKernel.comp (FiniteKernel.deterministic (obsAlloc P hP))
        (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)) := by
  funext e
  show FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP)
      (obsAlloc P hP e) =
    FiniteKernel.apply (FiniteKernel.deterministic (obsAlloc P hP) e)
      (FiberDisintegration.fiberLaw (obsAlloc P hP) (obsAlloc_surj P hP))
  exact (FiniteKernel.apply_pointMass _ _).symm

/-- **Ideal-tail factorization** (routing-partition projection): the ideal
protocol kernel over a nonempty phase list factors through the first phase's
source-allocation observation:

`apply μ (protocolKernel (ph₂ :: rest) Ks true)
  = apply (μ.map (obsAlloc P₂)) (fiberLaw ∘ (cut; observe) ∘ restTail)`.

The head kernel entry is irrelevant in the `true` branch (the ideal pre-reset
kernel replaces it), which is why the statement quantifies over it. -/
theorem idealProtocolKernel_cons_apply_factor
    (ph2 : LocalPhase N) (rest' : List (LocalPhase N))
    (K2 : FiniteKernel (Deck N) (Deck N))
    (restK' : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) :
    FiniteKernel.apply μ
        (protocolKernel (ph2 :: rest') (K2 :: restK') true) =
      FiniteKernel.apply μ
        (FiniteKernel.comp
          (FiniteKernel.deterministic (obsAlloc ph2.P ph2.hP))
          (FiniteKernel.comp
            (FiberDisintegration.fiberLaw (obsAlloc ph2.P ph2.hP)
              (obsAlloc_surj ph2.P ph2.hP))
            (FiniteKernel.comp
              (FiniteKernel.comp
                (FiniteKernel.deterministic (LocalPhase.destMap ph2))
                (FiberDisintegration.fiberLaw (obsAlloc ph2.Q ph2.hQ)
                  (obsAlloc_surj ph2.Q ph2.hQ)))
              (protocolKernel rest' restK' true)))) := by
  -- The `true` branch ignores the head kernel entry.
  have hhead : protocolKernel (ph2 :: rest') (K2 :: restK') true =
      protocolKernel (ph2 :: rest')
        (idealPreResetKernel ph2.P ph2.hP :: restK') true := by
    simp only [protocolKernel]
  rw [hhead]
  simp only [protocolKernel]
  -- LocalPhase.kernel ph₂ H = comp H (comp (det destMap) fiber_dest), and
  -- H = comp (det obs_src) fiber_src.
  have hlk :
      LocalPhase.kernel ph2 (idealPreResetKernel ph2.P ph2.hP) =
        FiniteKernel.comp
          (FiniteKernel.comp
            (FiniteKernel.deterministic (obsAlloc ph2.P ph2.hP))
            (FiberDisintegration.fiberLaw (obsAlloc ph2.P ph2.hP)
              (obsAlloc_surj ph2.P ph2.hP)))
          (FiniteKernel.comp
            (FiniteKernel.deterministic (LocalPhase.destMap ph2))
            (FiberDisintegration.fiberLaw (obsAlloc ph2.Q ph2.hQ)
              (obsAlloc_surj ph2.Q ph2.hQ))) := by
    show FiniteKernel.comp (idealPreResetKernel ph2.P ph2.hP)
        (FiniteKernel.comp
          (FiniteKernel.deterministic (LocalPhase.destMap ph2))
          (FiberDisintegration.fiberLaw (obsAlloc ph2.Q ph2.hQ)
            (obsAlloc_surj ph2.Q ph2.hQ))) = _
    rw [idealPreResetKernel_eq_comp_deterministic_fiberLaw]
  rw [hlk, FiniteKernel.comp_assoc, FiniteKernel.comp_assoc]

/-- **Ideal-tail contraction to the source observation**: the TV between two
ideal protocol tails over a nonempty phase list is at most the TV of the two
input laws observed through the FIRST phase's source partition. -/
theorem idealProtocolKernel_cons_tv_le_map_sourceObs
    (ph2 : LocalPhase N) (rest' : List (LocalPhase N))
    (K2 : FiniteKernel (Deck N) (Deck N))
    (restK' : List (FiniteKernel (Deck N) (Deck N)))
    (μ ν : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (protocolKernel (ph2 :: rest') (K2 :: restK') true))
      (FiniteKernel.apply ν (protocolKernel (ph2 :: rest') (K2 :: restK') true))
    ≤ Dist.tv (μ.map (obsAlloc ph2.P ph2.hP)) (ν.map (obsAlloc ph2.P ph2.hP)) := by
  classical
  haveI : Nonempty (Allocation N ph2.p (fun i => (ph2.P i).card)) :=
    Allocation.nonemptyOfPartition ph2.P ph2.hP
  -- The factorized tail kernel, on the source-allocation carrier.
  set Fk : FiniteKernel (Allocation N ph2.p (fun i => (ph2.P i).card)) (Deck N) :=
    FiniteKernel.comp
      (FiberDisintegration.fiberLaw (obsAlloc ph2.P ph2.hP)
        (obsAlloc_surj ph2.P ph2.hP))
      (FiniteKernel.comp
        (FiniteKernel.comp
          (FiniteKernel.deterministic (LocalPhase.destMap ph2))
          (FiberDisintegration.fiberLaw (obsAlloc ph2.Q ph2.hQ)
            (obsAlloc_surj ph2.Q ph2.hQ)))
        (protocolKernel rest' restK' true)) with hFk_def
  have hfac (lam : Dist (Deck N)) :
      FiniteKernel.apply lam (protocolKernel (ph2 :: rest') (K2 :: restK') true) =
        FiniteKernel.apply (lam.map (obsAlloc ph2.P ph2.hP)) Fk := by
    rw [idealProtocolKernel_cons_apply_factor,
        (FiniteKernel.apply_comp lam _ _).symm,
        FiniteKernel.apply_deterministic_eq_map, ← hFk_def]
  rw [hfac μ, hfac ν]
  have hcon := Dobrushin.dobrushin_contraction Fk
    (μ.map (obsAlloc ph2.P ph2.hP)) (ν.map (obsAlloc ph2.P ph2.hP))
  have h1 := Dobrushin.dobrushinCoeff_le_one Fk
  have h2 : 0 ≤ Dist.tv (μ.map (obsAlloc ph2.P ph2.hP))
      (ν.map (obsAlloc ph2.P ph2.hP)) := Dist.tv_nonneg _ _
  calc Dist.tv (FiniteKernel.apply (μ.map (obsAlloc ph2.P ph2.hP)) Fk)
        (FiniteKernel.apply (ν.map (obsAlloc ph2.P ph2.hP)) Fk)
      ≤ Dobrushin.dobrushinCoeff Fk *
          Dist.tv (μ.map (obsAlloc ph2.P ph2.hP))
            (ν.map (obsAlloc ph2.P ph2.hP)) := hcon
    _ ≤ 1 * Dist.tv (μ.map (obsAlloc ph2.P ph2.hP))
          (ν.map (obsAlloc ph2.P ph2.hP)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = Dist.tv (μ.map (obsAlloc ph2.P ph2.hP))
          (ν.map (obsAlloc ph2.P ph2.hP)) := by ring

/-- **The projection-only actual-schedule telescope** (guide §3.3, the
routing-partition projection for non-final rounds): the TV between the actual
finite protocol and the ideal reference is at most the sum of the per-phase
routing-partition projection charges (allocation-level, through the next
phase's source partition, at the actual prefix laws) plus the final phase's
full full-order charge.  Every non-final round is charged at the allocation
level; only `δ_final` is charged at full order. -/
theorem actualProtocol_tv_le_projectedTelescopeBound
    (phis : List (LocalPhase N)) (Fs : List (FiniteKernel (Deck N) (Deck N)))
    (μ : Dist (Deck N)) (hlen : phis.length = Fs.length) :
    Dist.tv (FiniteKernel.apply μ (actualProtocolKernel phis Fs))
      (FiniteKernel.apply μ (idealProtocolKernel phis Fs))
      ≤ actualProjectedTelescopeBound phis Fs μ := by
  classical
  induction phis generalizing Fs μ with
  | nil =>
    cases Fs with
    | nil =>
      simp [actualProtocolKernel, idealProtocolKernel, protocolKernel,
        actualProjectedTelescopeBound]
    | cons x xs =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons ph rest ih =>
    cases Fs with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons K restK =>
      have hlen' : rest.length = restK.length := by
        have h := hlen
        simp only [List.length_cons] at h
        omega
      cases restK with
      | nil =>
        -- Single phase: the empty tail is not allocation-determined, so the
        -- bound charges the full full-order TV.
        cases rest with
        | nil =>
          -- `apply μ (comp A identity) = apply μ A` needs the rewrite lemmas
          -- (not definitional), so expose the comp by iota first.
          have h1 : FiniteKernel.apply μ (actualProtocolKernel [ph] [K]) =
              FiniteKernel.apply μ (actualPhaseKernel ph K) := by
            show FiniteKernel.apply μ
                (FiniteKernel.comp (actualPhaseKernel ph K) FiniteKernel.identity) =
              FiniteKernel.apply μ (actualPhaseKernel ph K)
            rw [(FiniteKernel.apply_comp _ _ _).symm,
              FiniteKernel.apply_id_left]
          have h2 : FiniteKernel.apply μ (idealProtocolKernel [ph] [K]) =
              FiniteKernel.apply μ
                (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)) := by
            show FiniteKernel.apply μ
                (FiniteKernel.comp
                  (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))
                  FiniteKernel.identity)
              = FiniteKernel.apply μ
                (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))
            rw [(FiniteKernel.apply_comp _ _ _).symm,
              FiniteKernel.apply_id_left]
          rw [h1, h2]
          exact le_of_eq rfl
        | cons ph2 rest2 =>
          simp only [List.length_cons, List.length_nil] at hlen'
          omega
      | cons nextK restK' =>
        -- Two or more phases: peel phase 1 at the projection level.
        cases rest with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hlen'
          omega
        | cons ph2 rest' =>
          have hlen'' : (ph2 :: rest').length = (nextK :: restK').length := by
            have h := hlen'
            simp only [List.length_cons] at h
            omega
          -- Prefix laws after phase 1 (actual and ideal).
          set ν1 : Dist (Deck N) :=
            FiniteKernel.apply μ (actualPhaseKernel ph K) with hν1
          set ν2 : Dist (Deck N) :=
            FiniteKernel.apply μ
              (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP)) with hν2
          -- The actual protocol = prefix law ν₁ composed with the actual tail.
          have hA : FiniteKernel.apply μ
              (actualProtocolKernel (ph :: ph2 :: rest') (K :: nextK :: restK')) =
              FiniteKernel.apply ν1
                (actualProtocolKernel (ph2 :: rest') (nextK :: restK')) := by
            rw [actualProtocol_apply_cons]
          -- The ideal protocol = prefix law ν₂ composed with the ideal tail.
          have hI : FiniteKernel.apply μ
              (idealProtocolKernel (ph :: ph2 :: rest') (K :: nextK :: restK')) =
              FiniteKernel.apply ν2
                (protocolKernel (ph2 :: rest') (nextK :: restK') true) :=
            (FiniteKernel.apply_comp μ
              (LocalPhase.kernel ph (idealPreResetKernel ph.P ph.hP))
              (protocolKernel (ph2 :: rest') (nextK :: restK') true)).symm
          -- Triangle through the mixed middle law.
          have h_tri := Dist.tv_triangle
            (FiniteKernel.apply ν1
              (actualProtocolKernel (ph2 :: rest') (nextK :: restK')))
            (FiniteKernel.apply ν1
              (protocolKernel (ph2 :: rest') (nextK :: restK') true))
            (FiniteKernel.apply ν2
              (protocolKernel (ph2 :: rest') (nextK :: restK') true))
          -- Term 1: the tail difference at the shared ACTUAL prefix law ν₁.
          have h_tail := ih (nextK :: restK') ν1 hlen''
          -- Term 2: the phase-1 difference contracts to the source-observation
          -- TV — the routing-partition projection charge.
          have h_charge := idealProtocolKernel_cons_tv_le_map_sourceObs
            ph2 rest' nextK restK' ν1 ν2
          have h_charge_obs : Dist.tv
              (ν1.map (obsAlloc ph2.P ph2.hP))
              (ν2.map (obsAlloc ph2.P ph2.hP))
              = actualProjectedCharge ph ph2 K μ := by
            simp only [actualProjectedCharge, ← hν1, ← hν2]
          have h_charge_le : Dist.tv
              (FiniteKernel.apply ν1
                (protocolKernel (ph2 :: rest') (nextK :: restK') true))
              (FiniteKernel.apply ν2
                (protocolKernel (ph2 :: rest') (nextK :: restK') true))
              ≤ actualProjectedCharge ph ph2 K μ := by
            rw [← h_charge_obs]
            exact h_charge
          rw [hA, hI]
          calc Dist.tv
                (FiniteKernel.apply ν1
                  (actualProtocolKernel (ph2 :: rest') (nextK :: restK')))
                (FiniteKernel.apply ν2
                  (protocolKernel (ph2 :: rest') (nextK :: restK') true))
              ≤ Dist.tv
                  (FiniteKernel.apply ν1
                    (actualProtocolKernel (ph2 :: rest') (nextK :: restK')))
                  (FiniteKernel.apply ν1
                    (protocolKernel (ph2 :: rest') (nextK :: restK') true))
                + Dist.tv
                  (FiniteKernel.apply ν1
                    (protocolKernel (ph2 :: rest') (nextK :: restK') true))
                  (FiniteKernel.apply ν2
                    (protocolKernel (ph2 :: rest') (nextK :: restK') true)) := h_tri
            _ ≤ actualProjectedTelescopeBound (ph2 :: rest') (nextK :: restK') ν1
                  + actualProjectedCharge ph ph2 K μ :=
                add_le_add h_tail h_charge_le
            _ = actualProjectedTelescopeBound
                  (ph :: ph2 :: rest') (K :: nextK :: restK') μ := by
              show actualProjectedTelescopeBound (ph2 :: rest') (nextK :: restK') ν1
                  + actualProjectedCharge ph ph2 K μ
                = actualProjectedCharge ph ph2 K μ
                  + actualProjectedTelescopeBound (ph2 :: rest') (nextK :: restK')
                    (FiniteKernel.apply μ (actualPhaseKernel ph K))
              rw [← hν1]
              exact add_comm _ _

end Shufflemath.FiniteDeck
