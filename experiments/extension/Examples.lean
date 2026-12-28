import HumanCNL
open scoped HumanProof HumanCNL

namespace CNLExamples

theorem guardedWitness : ∀ x : ℕ, 0 < x → ∃ y : ℕ, x < y := by
  declarative
    forEach (x : ℕ) withGuard positive : 0 < x
    weShow ∃ y : ℕ, Nat.succ x ≤ y
    weDefine nextValue (u : ℕ) : ℕ := u + 1
    weDefine y : ℕ := nextValue x
    takeWitness y
    weHave nextLarger : x < y because Nat.lt_succ_self x
    exact nextLarger

theorem nestedGuard : ∀ P Q : Prop, P → (P → Q) → Q := by
  declarative
    forEach (P : Prop)
    forEach (Q : Prop)
    supposing h : P
    supposing k : P → Q
    weApply k
    exact h

theorem pairOrder (P Q : Prop) (l : P) (r : Q) : Q ∧ P := by
  declarative
    respectively (first : P) (second : Q) because [l, r]
    exact ⟨second, first⟩

theorem guardedCases (x : ℕ) : x = 0 ∨ 0 < x := by
  declarative
    distinguish hx : x = 0
    · exact Or.inl hx
    · exact Or.inr (Nat.pos_of_ne_zero hx)

theorem middleLink (a b c d : ℕ) (ab : a < b) (bc : b ≤ c) (cd : c < d) : b < d := by
  declarative
    recordLinks chain := [ab, bc, cd]
    citeLink 2 of chain as middle : b ≤ c
    citeLink 3 of chain as lastStep : c < d
    exact lt_of_le_of_lt middle lastStep

theorem compoundLink (P Q R : Prop) (h : P ∧ Q) (r : R) : Q ∧ R := by
  declarative
    recordLinks chain := [h, r]
    citeLink 1 of chain as both : P ∧ Q
    citeLink 2 of chain as finalStep : R
    exact ⟨both.2, finalStep⟩

theorem nativeCompatibility (P : Prop) (h : P) : P := by
  declarative
    weShow (id P)
    have native : P using [h]
    conclude P

#print axioms guardedWitness
#print axioms nestedGuard
#print axioms pairOrder
#print axioms guardedCases
#print axioms middleLink
#print axioms compoundLink
#print axioms nativeCompatibility
end CNLExamples
