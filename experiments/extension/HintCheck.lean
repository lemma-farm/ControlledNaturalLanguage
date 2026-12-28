import HumanProof
import ProseHint
open scoped HumanProof

theorem literalHint (P : Prop) (h : P) : P := by
  declarative
    Hint "Exactly one sentence with \"quotes\", λ, and $g(x) = 0$."
    exact h
#print axioms literalHint
