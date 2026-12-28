import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
noncomputable section
def marker : ℕ := 4
theorem reading {α : Type} [Inhabited α] (P : α → Prop) : ∀ a : α, P a → P a := by
  declarative
    intro a ha
    exact ha
