import Lake
open Lake DSL

package shufflemath where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "3b556f815b813d7d43e156c4ffc2c07abb413ce0"

-- TauCeti: sorting words (`Tuple.standardize`), the Bayer-Diaconis count and the Eulerian numbers, used in
-- `Shufflemath/RiffleLaw.lean`, and kernels and spectral theory for `Earlier/`.  This commit is built for the same Lean and Mathlib.
-- No `.git` at the end of the address: in some environments that form is rewritten to a host we may not use.
require TauCeti from git
  "https://github.com/TauCetiProject/TauCeti" @ "3ce8edf408412d482e05216b92902dc284404891"

@[default_target]
lean_lib Shufflemath

/-- Earlier work that the results do not use, frozen; see `Earlier.lean`. -/
lean_lib Earlier where
  -- Some of these files use `native_decide`, which trusts Lean's compiler.  `Shufflemath` may not.
  leanOptions := #[⟨`trustEvalAsAxioms, true⟩]
