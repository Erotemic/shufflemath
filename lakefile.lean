import Lake
open Lake DSL

package shufflemath where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "9a422c5b432b4aff2bbb4f8c6a3dd49f0c778e52"

@[default_target]
lean_lib Shufflemath
