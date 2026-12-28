import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
noncomputable section
theorem reading (P Q : Prop) : P → Q := by
  declarative
    intro hp
    claim nestedProof : Q :=
      have step_1 : ¬ P
      conclude
    conclude
