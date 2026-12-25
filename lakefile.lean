import Lake
open Lake DSL

package symmetric_two_arm

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.29.0"

@[default_target]
lean_lib SymmetricSquare
