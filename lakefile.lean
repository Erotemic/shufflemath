import Lake
open Lake DSL

package shufflemath where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

-- Tau Ceti: measure-theoretic probability kernels, spectral theory of reversible
-- Markov chains, and finite-dimensional operator perturbation results.
-- Official repository, pinned to the reviewed commit
-- 6a08df592dbe16c29dca320a9e3ee2425e573d66 (exact-compatible with the
-- production toolchain v4.37.0-rc1 and Mathlib 9a422c5, per
-- dev/tauceti-integration/prepare_probe.py dependency-plan.json).
-- Precompiled artifacts come from the public Tau Ceti cache service
-- (~/.lake/config.toml; see dev/tauceti-integration/README.md for the
-- reproducible bootstrap). The URL intentionally omits the `.git` suffix:
-- GitHub serves it identically, and in credential-proxy environments the
-- `.git` form may be rewritten to an unauthorized host.
require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "6a08df592dbe16c29dca320a9e3ee2425e573d66"

@[default_target]
lean_lib Shufflemath

/-- Earlier work that the results do not use, frozen; see `Earlier.lean`. -/
lean_lib Earlier
