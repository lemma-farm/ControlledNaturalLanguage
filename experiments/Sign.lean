import HumanProof
open scoped HumanProof
set_option humanProof.auto true
set_option maxHeartbeats 1500000
example (p : ℝ) (q : ℝ) (cnl1 : (p < q)) : ((p - q) < 0) := by
  declarative
    have cnl2 : ((p - q) < 0)
    conclude
