import Shufflemath.FiniteDeck.PositiveMinorization
import Shufflemath.FiniteDeck.BinaryStableSort
import Shufflemath.GSR
import Shufflemath.TotalVariation

open Shufflemath
open Shufflemath.FiniteDeck

/-!
# Typed acceptance consumer — obligation O3: positive-component minorization

Binding obligation (goal `20261203162023-wiz03m` §4 finite-model obligations;
finish guide §4 "For positive-component minorization"): this consumer **fails
to compile against the current implementation** (the production module
`Shufflemath.FiniteDeck.PositiveMinorization` does not exist yet).

Contract (finish guide §4, verbatim strategy):

* an explicit **state-independent permutation-action mixture** containing a
  fair full-deck `a`-shuffle (`a ≥ N`) with weight `eta > 0`;
* each particular rank has at least one distinct-label assignment, giving
  **atom ≥ 1/a^N**; the uniform target mass is `1/N!`, hence
  **`alpha = eta·N!/a^N > 0`** (a conservative lower mass — no exact minimum
  Eulerian formula needed);
* residual normalized when `alpha < 1`, `alpha = 1` handled separately
  (note `alpha ≤ eta ≤ 1` is automatic since `N! ≤ N^N ≤ a^N`);
* stationarity of the uniform for every permutation-action component
  (`MixingBound.stationary_permutationActionKernel`) gives residual
  stationarity;
* TV contraction `(1-alpha)^t · TV(mu, U)` for repeated blocks;
* this is a concrete finite model and an actual positive-component proof —
  NOT a claim that all correlated physical models minorize (a fixed cut can
  have restricted support; `q = 0/1` boundaries may not mix).

Positive control instance (pinned): `N = 3`, `a = 3`, `eta = 1/2`, giving
`alpha = (1/2)·6/27 = 1/9`; from a point mass,
`TV(K x, U) ≤ (8/9)·TV(δ_x, U) = (8/9)·(5/6) = 20/27`.
-/

section Contract

/-- **O3 — atom bound.**  Every particular rank (deck permutation) has at
least one distinct-label assignment, so the fair full-deck `a`-shuffle puts
atom mass at least `1/a^N` at every permutation, from every start. -/
theorem c_aShuffle_atom (N a : Nat) (hn : 0 < N) (ha : N ≤ a) (x σ : Deck N) :
    (1 : Rat) / (a ^ N : Rat) ≤
      Dist.mass (Dist.apply (Dist.pointMass x) (aShuffleKernel N a hn ha)) σ :=
  aShuffleKernel_atom

/-- **O3 — the minorization constant.** -/
theorem c_minorization_alpha_def (N a : Nat) (eta : Rat) :
    minorizationAlpha N a eta = eta * (N.factorial : Rat) / (a ^ N : Rat) :=
  minorizationAlpha_def

/-- **O3 — kernel minorizes the uniform target.**  Every row of the mixture
dominates `alpha · U` pointwise (uniform target mass `1/N!` per atom). -/
theorem c_kernel_ge (N a : Nat) (hn : 0 < N) (ha : N ≤ a) (eta : Rat)
    (heta : 0 < eta ∧ eta ≤ 1) (x σ : Deck N) :
    minorizationAlpha N a eta * Dist.mass (GSR.uniformDist (Deck N)) σ ≤
      Dist.mass (Dist.apply (Dist.pointMass x)
        (minorizationMixture N a eta hn ha heta)) σ :=
  minorization_kernel_ge

/-- **O3 — TV contraction.**  Repeated blocks contract the TV distance to the
uniform at rate `(1 - alpha)`. -/
theorem c_contraction (N a : Nat) (hn : 0 < N) (ha : N ≤ a) (eta : Rat)
    (heta : 0 < eta ∧ eta ≤ 1) (t : Nat) (mu : Shufflemath.Dist (Deck N)) :
    Dist.tv (Dist.run (minorizationMixture N a eta hn ha heta) t mu)
        (GSR.uniformDist (Deck N)) ≤
      (1 - minorizationAlpha N a eta) ^ t *
        Dist.tv mu (GSR.uniformDist (Deck N)) :=
  minorization_contraction

/-- **O3 — instance alpha pin.**  `N = 3`, `a = 3`, `eta = 1/2`:
`alpha = (1/2)·3!/3^3 = (1/2)·(6/27) = 1/9`. -/
theorem c_instance_alpha : minorizationAlpha 3 3 (1 / 2 : Rat) = 1 / 9 :=
  minorization_instance_alpha

/-- **O3 — instance one-step contraction.**  From any point mass on `Deck 3`:
`TV(K x, U) ≤ (1 − 1/9)·(5/6) = 20/27`. -/
theorem c_instance_one_step (x : Deck 3) :
    Dist.tv (Dist.run (minorizationMixture 3 3 (1 / 2 : Rat) (by decide) (by decide)
        ⟨by norm_num, by norm_num⟩) 1 (Dist.pointMass x))
        (GSR.uniformDist (Deck 3)) ≤ 20 / 27 :=
  minorization_instance_one_step

end Contract