import HumanProof
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 1500000
example (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) : (d = a) := by
  declarative
    calc
      a = b
      b ≤ c
      c < d
    conclude
