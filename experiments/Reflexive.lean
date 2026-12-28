import HumanProof
open scoped HumanProof
set_option humanProof.auto true
set_option maxHeartbeats 1500000
example (z : ℝ) : (z = z) := by
  declarative
    have cnl1 : (z = z)
    conclude
