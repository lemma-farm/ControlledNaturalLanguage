import HumanProof
open scoped HumanProof
set_option humanProof.auto false
-- Generated from the mixed real calculation. The external target is intentionally independent.
example (a b c d u v : ℝ) : u = v := by
  declarative
    calc
      a = b
      b ≤ c
      c < d
    conclude
