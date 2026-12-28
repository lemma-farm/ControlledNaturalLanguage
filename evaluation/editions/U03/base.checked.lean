import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
#record reading (a b : ℝ) (f : ℝ → ℝ) (continuous : ContinuousOn f (Set.Icc a b)) (y : ℝ) (signs : (f a < y ∧ y < f b) ∨ (f a > y ∧ y > f b)) : ∃ c : ℝ, c ∈ Set.Ioo a b ∧ f c = y := by
  declarative
    have step_1 : a ≤ b
    Hint "The theorem says that a continuous function on a closed interval achieves all the values between the values at the endpoints."
    claim step_2 : (f a < y ∧ y < f b) → (∃ c : ℝ, c ∈ Set.Ioo a b ∧ f c = y) :=
      intro increasing
      let g : ℝ → ℝ := fun x => f x - y
      have step_3 : g a < 0
      have step_4 : g b > 0
      choose ⟨c, hc, zero⟩ : ∃ c : ℝ, c ∈ Set.Ioo a b ∧ g c = 0
      have step_5 : g c = 0 → f c = y
      conclude
    claim step_6 : (f a > y ∧ y > f b) → (∃ c : ℝ, c ∈ Set.Ioo a b ∧ f c = y) :=
      intro decreasing
      let g : ℝ → ℝ := fun x => y - f x
      have step_7 : g a < 0
      have step_8 : g b > 0
      choose ⟨c, hc, zero⟩ : ∃ c : ℝ, c ∈ Set.Ioo a b ∧ g c = 0
      have step_9 : g c = 0 → f c = y
      conclude
    conclude
