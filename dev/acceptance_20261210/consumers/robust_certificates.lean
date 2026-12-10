import Shufflemath.FiniteDeck.RobustControl
import Shufflemath.GSR
import Shufflemath.KernelReset
import Shufflemath.TotalVariation

open Shufflemath
open Shufflemath.FiniteDeck

/-!
# Typed acceptance consumer — obligation O4: instantiated robust operational
# certificates (N=4 positive control)

Binding obligation (goal `20261203162023-wiz03m` §4 finite-model obligations;
finish guide §4 "One sampled subset exchange"): this consumer **fails to
compile against the current implementation** (the production module
`Shufflemath.FiniteDeck.RobustControl` does not exist yet).

Contract (finish guide §4, verbatim):

* reuse the uniform-range certificate (`FixedPairExchange.
  fixedPairKernel_eq_uniformOverRange`, `fixedPairAlloc_range_card`,
  `FiberDisintegration.tv_fiber_lift` / uniform-range overlap), followed by
  the existing terminal bound; for the exact product version use the existing
  `EulerianBridge` and terminal-row machinery; **do not replace the production
  scalar with a larger bound and still claim equality** — the ACTUAL TV stays
  pinned at its exact value, the certificate is the separate certified bound;
* small positive-size nontrivial physical control: `N=4`, split `2/2`, `k=1`,
  `r=s=4`: **exact actual TV = 1/3** (oracle `test_relabel`); the exact
  product certificate is **`1123/3072 < 2/5`**;
* recovery by appended direct full-deck fair GSR follows by a uniform row
  bound and `KernelReset.apply_tv_of_row_bound` (use
  `MixingBound.stationary_permutationActionKernel` if needed);
* **distinguish a failure to certify from an actual TV failure**; validate
  epsilon and costs consistently at public APIs (the CLI uses strict
  `budget < epsilon`; some standalone robust functions use `≤` — document
  semantics rather than mixing the two).  The pins below use strict `<` for
  the certificate claims and exact `=` for the actual TV.
-/

section Contract

/-- **O4 — exact actual TV of the N=4 control** (one sampled size-1 pair
exchange `k=1` on the `2/2` split, then `r=s=4` binary riffles per pile),
from every start deck.  This is the ACTUAL TV (oracle-confirmed), not a
bound. -/
theorem c_robust_actual_tv (x : Deck 4) :
    Dist.tv (Dist.apply (Dist.pointMass x) robustFourCardKernel)
        (GSR.uniformDist (Deck 4)) = 1 / 3 :=
  robust_four_card_actual_tv

/-- **O4 — product TV side** (the two independent pile-riffle chains, exact
Eulerian-bridge value). -/
theorem c_robust_product_tv : robustProductTV 2 2 4 4 = 33 / 1024 :=
  robust_product_tv_pin

/-- **O4 — the exact product certificate.**  With exchange range
`R = C(2,1)·C(2,1) = 4` inside `M = C(4,2) = 6` memberships (uniform-range
overlap cost `1 − R/M = 1/3`) plus the product TV:
`min(1, 1/3 + 33/1024) = 1123/3072`. -/
theorem c_robust_product_certificate : robustProductCertificate = 1123 / 3072 :=
  robust_product_certificate_pin

/-- **O4 — the certificate beats the 2/5 target** (strict `<`, per the public
API epsilon semantics). -/
theorem c_robust_certificate_lt : robustProductCertificate < 2 / 5 :=
  robust_certificate_lt

/-- **O4 — the certificate is valid for the actual TV** (the actual TV is not
replaced by the larger bound: `1/3 ≤ 1123/3072`). -/
theorem c_robust_certificate_valid : (1 / 3 : Rat) ≤ robustProductCertificate :=
  robust_certificate_valid

/-- **O4 — recovery by appended direct full-deck fair GSR.**  There is a
uniform row bound `δ < 1` for the appended fair GSR, and hence (via
`apply_tv_of_row_bound`) a one-step certified TV bound `δ < 1` for the
composed protocol from every start. -/
theorem c_robust_recovery :
    ∃ δ : Rat, δ < 1 ∧
      (∀ y : Deck 4,
        Dist.tv (fairFullDeckGSR4 y) (GSR.uniformDist (Deck 4)) ≤ δ) ∧
      (∀ x : Deck 4,
        Dist.tv (Dist.apply (Dist.pointMass x)
            (FiniteKernel.comp robustFourCardKernel fairFullDeckGSR4))
          (GSR.uniformDist (Deck 4)) ≤ δ) :=
  robust_recovery

end Contract