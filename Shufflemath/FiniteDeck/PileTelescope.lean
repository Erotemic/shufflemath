module

public import Shufflemath.FiniteDeck.EmbedRowBound
public import Shufflemath.Dobrushin
public import Shufflemath.KernelReset
public import Shufflemath.FiniteDeck.MixingBound
public import Shufflemath.FiniteDeck.RelabelInvariance

@[expose]
public section

/-!
# Per-pile telescope (L0/§3.3 groundwork)

The arbitrary-pile generalization of the per-pile row bound
(`pileFiniteKernel_tv_le`): chain the per-pile finite kernels and the ideal
twins over `List.finRange p` and compare their outputs under an arbitrary start
law `μ`.  The bound is the sum of the per-pile row bounds
`∑ i, choose(n_i,2)/a_i` — law-independent, since the row bound is uniform over
decks.

Proved by the same triangle + Dobrushin-contraction structure as
`protocol_tv_le_telescopeBound`: at each step the shared suffix contracts
(`dobrushin_contraction` + `dobrushinCoeff_le_one`), and the phase-1 difference
is bounded by the per-pile row bound via `apply_tv_of_row_bound`.

The zero-pile degenerate case lands as the explicit empty-list anchor; the
deterministic-start form is the `pointMass` corollary.
-/

namespace Shufflemath
namespace FiniteDeck

open Shufflemath
open Shufflemath.FiniteDeck
open Shufflemath.PermutationLaw

variable {N : Nat}

/-- Compose a list of kernels in execution order, first `K`, then `L`. -/
noncomputable def pileCompKernels : List (FiniteKernel (Deck N) (Deck N)) → FiniteKernel (Deck N) (Deck N)
  | [] => FiniteKernel.identity
  | K :: rest => FiniteKernel.comp K (pileCompKernels rest)

/-- **Per-pile telescope** — the general TV comparison for an arbitrary start law
`μ` over any list of piles: the chain of `K` kernels is within the sum of the
per-pile row bounds of the chain of `Js` kernels. -/
theorem pileTelescope_list {N p : Nat} (piles : List (Fin p))
    (K : Fin p → FiniteKernel (Deck N) (Deck N))
    (Js : Fin p → FiniteKernel (Deck N) (Deck N))
    (bound : Fin p → Rat)
    (hbound : ∀ i d, Dist.tv (K i d) (Js i d) ≤ bound i)
    (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (pileCompKernels (piles.map K)))
      (FiniteKernel.apply μ (pileCompKernels (piles.map Js)))
      ≤ (piles.map bound).sum := by
  induction piles generalizing μ with
  | nil =>
    simp [pileCompKernels, FiniteKernel.apply_id_left, Dist.tv_self]
  | cons i rest ih =>
    have hF : FiniteKernel.apply μ (pileCompKernels ((i :: rest).map K)) =
        FiniteKernel.apply (FiniteKernel.apply μ (K i)) (pileCompKernels (rest.map K)) := by
      simp only [List.map_cons]
      show FiniteKernel.apply μ (FiniteKernel.comp (K i) (pileCompKernels (rest.map K))) = _
      rw [(FiniteKernel.apply_comp μ (K i) _).symm]
    have hI : FiniteKernel.apply μ (pileCompKernels ((i :: rest).map Js)) =
        FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map Js)) := by
      simp only [List.map_cons]
      show FiniteKernel.apply μ (FiniteKernel.comp (Js i) (pileCompKernels (rest.map Js))) = _
      rw [(FiniteKernel.apply_comp μ (Js i) _).symm]
    rw [hF, hI]
    have h_tri := Dist.tv_triangle
      (FiniteKernel.apply (FiniteKernel.apply μ (K i)) (pileCompKernels (rest.map K)))
      (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map K)))
      (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map Js)))
    have h_contract : Dist.tv
        (FiniteKernel.apply (FiniteKernel.apply μ (K i)) (pileCompKernels (rest.map K)))
        (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map K)))
        ≤ Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) := by
      have hcon := Dobrushin.dobrushin_contraction (pileCompKernels (rest.map K))
        (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i))
      have hle : Dobrushin.dobrushinCoeff (pileCompKernels (rest.map K)) ≤ 1 :=
        Dobrushin.dobrushinCoeff_le_one _
      have hnn : 0 ≤ Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) :=
        Dist.tv_nonneg _ _
      calc Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ (K i))
              (pileCompKernels (rest.map K)))
            (FiniteKernel.apply (FiniteKernel.apply μ (Js i))
              (pileCompKernels (rest.map K)))
          ≤ Dobrushin.dobrushinCoeff (pileCompKernels (rest.map K)) *
              Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) := hcon
        _ ≤ 1 * Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) :=
          mul_le_mul_of_nonneg_right hle hnn
        _ = Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) := by ring
    have h_row : Dist.tv (FiniteKernel.apply μ (K i)) (FiniteKernel.apply μ (Js i)) ≤ bound i :=
      apply_tv_of_row_bound (K i) (Js i) μ (bound i) (hbound i)
    have h_bound := ih (FiniteKernel.apply μ (Js i))
    calc Dist.tv
          (FiniteKernel.apply (FiniteKernel.apply μ (K i)) (pileCompKernels (rest.map K)))
          (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map Js)))
        ≤ Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ (K i)) (pileCompKernels (rest.map K)))
            (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map K)))
          + Dist.tv
            (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map K)))
            (FiniteKernel.apply (FiniteKernel.apply μ (Js i)) (pileCompKernels (rest.map Js))) :=
          h_tri
      _ ≤ bound i + (rest.map bound).sum := by
          apply add_le_add (le_trans h_contract h_row) h_bound
      _ = (List.map bound (i :: rest)).sum := by simp [List.map_cons, List.sum_cons]

/-- The actual p-pile protocol: the per-pile finite kernels chained over List.finRange p. -/
noncomputable def pileActualProtocol (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (a : Fin p → Nat) (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) :
    FiniteKernel (Deck N) (Deck N) :=
  pileCompKernels ((List.finRange p).map fun i => pileFiniteKernel N p n hsum i (a i) (ha i) (hn i))

/-- The ideal p-pile protocol: the per-pile ideal kernels chained the same way. -/
noncomputable def pileIdealProtocol (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) :
    FiniteKernel (Deck N) (Deck N) :=
  pileCompKernels ((List.finRange p).map fun i => pileIdealKernel N p n hsum i)

/-- The telescope bound: the sum of the per-pile row bounds (law-independent, since the
per-pile row bound is uniform over decks). -/
noncomputable def pileTelescopeBound (p : Nat) (n : Fin p → Nat)
    (a : Fin p → Nat) : Rat :=
  ((List.finRange p).map (fun i => ((n i).choose 2 : Rat) / a i)).sum

/-- **Per-pile protocol telescope** — the general TV comparison for an arbitrary start
law `μ`: the actual p-pile protocol (chain of per-pile finite kernels) is within
`∑ i, choose(n_i,2)/a_i` of the ideal p-pile protocol. At `a_i = 2^t_i` this is the
`∑ i, choose(n_i,2)/2^t_i` the guides state. -/
theorem pileProtocol_tv_le_telescopeBound (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (pileActualProtocol N p n hsum a ha hn))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBound p n a :=
  pileTelescope_list (List.finRange p)
    (fun i => pileFiniteKernel N p n hsum i (a i) (ha i) (hn i))
    (fun i => pileIdealKernel N p n hsum i)
    (fun i => ((n i).choose 2 : Rat) / a i)
    (fun i d => pileFiniteKernel_tv_le N p n hsum i (a i) (ha i) (hn i) d)
    μ

/-- **Terminal bound**: the per-pile actual protocol's output law is within the
telescope bound (and in particular at most `1`) of the ideal protocol's output law
for every start law `μ` — including every deterministic start. -/
theorem pileProtocol_tv_le_min_one (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (pileActualProtocol N p n hsum a ha hn))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ min 1 (pileTelescopeBound p n a) :=
  le_min (Dist.tv_le_one _ _) (pileProtocol_tv_le_telescopeBound N p n hsum a ha hn μ)

/-- **Deterministic-start form**: chained from any deterministic start `d`, the actual
p-pile protocol is within the telescope bound of the ideal p-pile protocol. -/
theorem pileProtocol_tv_le_telescopeBound_pointMass (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) (d : Deck N) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileActualProtocol N p n hsum a ha hn))
      (FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBound p n a :=
  pileProtocol_tv_le_telescopeBound N p n hsum a ha hn (Dist.pointMass d)

/-- **Zero-pile degenerate case**: with no piles, the actual and ideal protocols are
both the identity kernel, so every start law — in particular a deterministic start — is
returned unchanged and the TV is exactly zero. -/
theorem pileProtocol_tv_zero_piles (N : Nat)
    (n : Fin 0 → Nat) (hsum : ∑ _ : Fin 0, n _ = N)
    (a : Fin 0 → Nat) (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ (pileActualProtocol N 0 n hsum a ha hn))
      (FiniteKernel.apply μ (pileIdealProtocol N 0 n hsum)) = 0 := by
  simp only [pileActualProtocol, pileIdealProtocol, List.finRange_zero,
    List.map_nil, pileCompKernels, FiniteKernel.apply_id_left, Dist.tv_self]

/-- **t_i-riffle form**: with `a_i = 2 ^ t_i` (the `t_i`-fold binary-riffle alphabet),
the telescope bound is `∑ i, choose(n_i, 2)/2^{t_i}` — the guide's per-pile row bound
for the `t_i`-riffle protocol. -/
theorem pileProtocol_tv_le_telescopeBound_powerTwo (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (hn : ∀ i, 0 < n i)
    (μ : Dist (Deck N)) :
    Dist.tv (FiniteKernel.apply μ
        (pileActualProtocol N p n hsum (fun i => 2 ^ t i) (fun i => by positivity) hn))
      (FiniteKernel.apply μ (pileIdealProtocol N p n hsum))
      ≤ pileTelescopeBound p n (fun i => 2 ^ t i) :=
  pileProtocol_tv_le_telescopeBound N p n hsum (fun i => 2 ^ t i)
    (fun i => by positivity) hn μ

/-- Generic stationarity: if every kernel in the chain preserves the uniform deck law,
so does the composed kernel (induction on the list). -/
theorem pileIdealKernels_stationary {N p : Nat} (piles : List (Fin p))
    (J : Fin p → FiniteKernel (Deck N) (Deck N))
    (stationary : ∀ i, FiniteKernel.apply (GSR.uniformDist (Deck N)) (J i) =
      GSR.uniformDist (Deck N)) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (pileCompKernels (piles.map J)) =
      GSR.uniformDist (Deck N) := by
  induction piles with
  | nil =>
    simp [pileCompKernels, FiniteKernel.apply_id_left]
  | cons i rest ih =>
    simp only [List.map_cons]
    show FiniteKernel.apply (GSR.uniformDist (Deck N))
        (FiniteKernel.comp (J i) (pileCompKernels (rest.map J))) = GSR.uniformDist (Deck N)
    rw [(FiniteKernel.apply_comp _ _ _).symm]
    rw [stationary i]
    exact ih

/-- **Ideal-protocol stationarity**: the uniform deck law is preserved by the
chained per-pile ideal protocol (each per-pile ideal kernel is a
`permutationActionKernel`, which is stationary — `stationary_permutationActionKernel`). -/
theorem pileIdealProtocol_stationary (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N) :
    FiniteKernel.apply (GSR.uniformDist (Deck N)) (pileIdealProtocol N p n hsum) =
      GSR.uniformDist (Deck N) :=
  pileIdealKernels_stationary (List.finRange p)
    (fun i => pileIdealKernel N p n hsum i)
    (fun i => stationary_permutationActionKernel (pileIdealNoise N p n hsum i))

/-- **Terminal comparison**: for the uniform start law, the actual p-pile protocol
is within the telescope bound of the uniform deck — the same bound as the ideal
comparison, with the ideal side collapsed to the uniform deck by stationarity. -/
theorem pileActualProtocol_tv_uniform_le_telescopeBound (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) :
    Dist.tv (FiniteKernel.apply (GSR.uniformDist (Deck N))
        (pileActualProtocol N p n hsum a ha hn))
      (GSR.uniformDist (Deck N))
      ≤ pileTelescopeBound p n a := by
  have h := pileProtocol_tv_le_telescopeBound N p n hsum a ha hn
    (GSR.uniformDist (Deck N))
  rw [pileIdealProtocol_stationary N p n hsum] at h
  exact h

/-- **t_i-riffle uniform-start terminal bound**: the guide's `∑ i, choose(n_i,2)/2^{t_i}`
bound for the uniform start. -/
theorem pileActualProtocol_tv_uniform_le_telescopeBound_powerTwo (N p : Nat)
    (n : Fin p → Nat) (hsum : (∑ k, n k) = N) (t : Fin p → Nat) (hn : ∀ i, 0 < n i) :
    Dist.tv (FiniteKernel.apply (GSR.uniformDist (Deck N))
        (pileActualProtocol N p n hsum (fun i => 2 ^ t i)
          (fun i => by positivity) hn))
      (GSR.uniformDist (Deck N))
      ≤ pileTelescopeBound p n (fun i => 2 ^ t i) := by
  have h := pileProtocol_tv_le_telescopeBound N p n hsum (fun i => 2 ^ t i)
    (fun i => by positivity) hn (GSR.uniformDist (Deck N))
  rw [pileIdealProtocol_stationary N p n hsum] at h
  exact h

/-- **Per-pile ideal kernel at a deterministic start** — relabel invariance:
the TV of the ideal row at `pointMass d` from the uniform deck is the deck-level
TV of the per-pile uniform law from the uniform deck. This is the exact identity
behind the physical anchor (`uniformDeck_relabel_invariant` shape) at the
single-pile level. -/
theorem pileIdealKernel_tv_pointMass (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (d : Deck N) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileIdealKernel N p n hsum i))
      (GSR.uniformDist (Deck N)) =
      Dist.tv (pileIdealNoise N p n hsum i) (GSR.uniformDist (Deck N)) := by
  rw [FiniteKernel.apply_pointMass]
  unfold pileIdealKernel
  rw [permutationActionKernel_eq_map]
  have h16 : Dist.tv
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileIdealNoise N p n hsum i))
      (GSR.uniformDist (Deck N)) =
      Dist.tv (pileIdealNoise N p n hsum i) (GSR.uniformDist (Deck N)) := by
    have h := tv_bijective_invariance (relabel_equiv d)
      (pileIdealNoise N p n hsum i) (GSR.uniformDist (Deck N))
    rw [show (relabel_equiv d).toFun = (fun p : Deck N => Equiv.trans p d) from rfl] at h
    rw [uniformDeck_relabel_invariant N d] at h
    exact h
  exact h16

/-- **Per-pile finite kernel at a deterministic start** — the same relabel
invariance for the finite (GSR) noise law. -/
theorem pileFiniteKernel_tv_pointMass (N p : Nat) (n : Fin p → Nat) (hsum : (∑ k, n k) = N)
    (i : Fin p) (a : Nat) (ha : 0 < a) (hn : 0 < n i) (d : Deck N) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileFiniteKernel N p n hsum i a ha hn))
      (GSR.uniformDist (Deck N)) =
      Dist.tv (pileFiniteNoise N p n hsum i a ha hn) (GSR.uniformDist (Deck N)) := by
  rw [FiniteKernel.apply_pointMass]
  unfold pileFiniteKernel
  rw [permutationActionKernel_eq_map]
  have h16 : Dist.tv
      (Convexity.StdSimplex.map (fun p => Equiv.trans p d) (pileFiniteNoise N p n hsum i a ha hn))
      (GSR.uniformDist (Deck N)) =
      Dist.tv (pileFiniteNoise N p n hsum i a ha hn) (GSR.uniformDist (Deck N)) := by
    have h := tv_bijective_invariance (relabel_equiv d)
      (pileFiniteNoise N p n hsum i a ha hn) (GSR.uniformDist (Deck N))
    rw [show (relabel_equiv d).toFun = (fun p : Deck N => Equiv.trans p d) from rfl] at h
    rw [uniformDeck_relabel_invariant N d] at h
    exact h
  exact h16

/-- **Composite-level deterministic-start terminal comparison**: from a
  deterministic start `d`, the actual p-pile protocol is within the telescope
  bound of the ideal p-pile protocol's output at `d`, and by the triangle it
  stays within the telescope bound plus the ideal-side residual of the uniform
  deck law.  This is the deterministic analogue of
  `pileActualProtocol_tv_uniform_le_telescopeBound`, where the ideal side
  collapses by stationarity; at the deterministic start the ideal side is
  genuinely nonzero — the per-pile `pileIdealKernel_tv_pointMass` /
  `pileFiniteKernel_tv_pointMass` identities are the building bricks for that
  residual. -/
theorem pileActualProtocol_tv_pointMass_uniform_le_telescopeBound (N p : Nat) (n : Fin p → Nat)
    (hsum : (∑ k, n k) = N) (a : Fin p → Nat)
    (ha : ∀ i, 0 < a i) (hn : ∀ i, 0 < n i) (d : Deck N) :
    Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileActualProtocol N p n hsum a ha hn))
      (GSR.uniformDist (Deck N))
      ≤ pileTelescopeBound p n a +
        Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum))
          (GSR.uniformDist (Deck N)) :=
  calc Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileActualProtocol N p n hsum a ha hn))
        (GSR.uniformDist (Deck N))
      ≤ Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileActualProtocol N p n hsum a ha hn))
          (FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum))
        + Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum))
          (GSR.uniformDist (Deck N)) :=
        Dist.tv_triangle _ _ _
    _ ≤ pileTelescopeBound p n a +
          Dist.tv (FiniteKernel.apply (Dist.pointMass d) (pileIdealProtocol N p n hsum))
            (GSR.uniformDist (Deck N)) := by
        gcongr
        exact pileProtocol_tv_le_telescopeBound_pointMass N p n hsum a ha hn d

end FiniteDeck
end Shufflemath
