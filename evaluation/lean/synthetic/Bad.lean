import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
noncomputable section
def marker : ℕ := True.intro
theorem reading (a : ℕ) : a = a := by
  declarative
    have rejected : a = False
    conclude
