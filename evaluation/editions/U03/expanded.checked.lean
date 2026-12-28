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
      have step_5 : ContinuousOn f (Set.Icc a b)
      have step_6 : ContinuousOn (fun _ : ℝ => y) (Set.Icc a b)
      have step_7 : ContinuousOn g (Set.Icc a b)
      have step_8 : g a = f a - y ∧ f a - y < 0
      have step_9 : g b = f b - y ∧ f b - y > 0
      have step_10 : ContinuousOn g (Set.Icc a b) → g a < 0 → 0 < g b → ∃ z : ℝ, z ∈ Set.Ioo a b ∧ g z = 0
      have step_11 : g c = 0 → f c = y
      have step_12 : g c = 0 → 0 = g c ∧ g c = f c - y ∧ y = f c
      have step_13 : y = f c → f c = y ∧ c ∈ Set.Ioo a b
      conclude
    claim step_14 : (f a > y ∧ y > f b) → (∃ c : ℝ, c ∈ Set.Ioo a b ∧ f c = y) :=
      intro decreasing
      let g : ℝ → ℝ := fun x => y - f x
      have step_15 : g a < 0
      have step_16 : g b > 0
      choose ⟨c, hc, zero⟩ : ∃ c : ℝ, c ∈ Set.Ioo a b ∧ g c = 0
      have step_17 : ContinuousOn (fun _ : ℝ => y) (Set.Icc a b)
      have step_18 : ContinuousOn f (Set.Icc a b)
      have step_19 : ContinuousOn g (Set.Icc a b)
      have step_20 : g a = y - f a ∧ y - f a < 0
      have step_21 : g b = y - f b ∧ y - f b > 0
      have step_22 : ContinuousOn g (Set.Icc a b) → g a < 0 → 0 < g b → ∃ z : ℝ, z ∈ Set.Ioo a b ∧ g z = 0
      have step_23 : g c = 0 → f c = y
      have step_24 : g c = 0 → 0 = g c ∧ g c = y - f c ∧ f c = y
      have step_25 : (f a < y ∧ y < f b ∨ f a > y ∧ y > f b) ∧ (∃ c : ℝ, c ∈ Set.Ioo a b ∧ f c = y)
      conclude
    conclude
