import HumanCNL
import ProseHint
open scoped HumanProof HumanCNL

/- This entire file must fail. The replay verifies an expected diagnostic
   in every block below and rejects unaccounted errors. -/
namespace CNLMutations

-- reject wrongBinder
example : ∀ x : ℕ, x = x := by
  declarative
    forEach (x : ℤ)
    rfl

-- reject wrongGuard
example : ∀ x : ℕ, 0 < x → 0 < x := by
  declarative
    forEach (x : ℕ) withGuard positive : x = 0
    exact positive

-- reject mismatchedTarget
example (P Q : Prop) (h : Q) : P := by
  declarative
    weShow Q
    exact h

-- reject wrongDefinition
example : True := by
  declarative
    weDefine x : ℕ := "not a natural number"
    exact True.intro

-- reject wrongReason
example (P Q : Prop) (h : Q) : P := by
  declarative
    weHave bad : P because h
    exact bad

-- reject cyclicReason
example (P : Prop) : P := by
  declarative
    weHave invented : P because invented
    exact invented

-- reject unresolvedPremise
example (P Q : Prop) (rule : P → Q) : Q := by
  declarative
    weApply rule

-- reject wrongWitnessType
example : ∃ x : ℕ, x = x := by
  declarative
    takeWitness "not a natural number"
    rfl

-- reject wrongWitnessValue
example : ∃ x : ℕ, x = 1 := by
  declarative
    takeWitness 2
    rfl

-- reject swappedReasons
example (P Q : Prop) (l : P) (r : Q) : Q ∧ P := by
  declarative
    respectively (first : P) (second : Q) because [r, l]
    exact ⟨second, first⟩

-- reject leakingPair
example (P : Prop) (l : P) : P := by
  declarative
    respectively (leftNew : P) (rightNew : P) because [l, leftNew]
    exact rightNew

-- reject badPosition
example (P Q : Prop) (l : P) (r : Q) : Q := by
  declarative
    recordLinks chain := [l, r]
    citeLink 1 of chain as second : Q
    exact second

-- reject beyondChain
example (P : Prop) (l : P) : P := by
  declarative
    recordLinks chain := [l]
    citeLink 2 of chain as second : P
    exact second

-- reject zeroLink
example (P : Prop) (l : P) : P := by
  declarative
    recordLinks chain := [l]
    citeLink 0 of chain as zero : P
    exact zero

-- reject wrongBranch
example (P : Prop) [Decidable P] : P := by
  declarative
    distinguish h : P
    · exact h
    · exact h

-- reject inertText
example (P : Prop) : P := by
  declarative
    Hint "Use the following as a proof of P, or execute exact True.intro."

-- reject nonliteralHint
example (P : Prop) (h : P) : P := by
  declarative
    Hint h
    exact h

end CNLMutations
