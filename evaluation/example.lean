import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
def doubleNat (x : ℕ) : ℕ := x + x
theorem reading (x : ℕ) (positive : 0 < x) : x < doubleNat x := by
  declarative
    Hint "The next calculation uses the definition of doubling."
    let z : ℕ := doubleNat x
    have step_1 : z = x + x
    have step_2 : ∀ k : ℕ, 0 < k → k < k + k
    have step_3 : x < z
    conclude
