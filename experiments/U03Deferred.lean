import HumanProof
open scoped HumanProof

-- Generated from the expanded Bolzano reading. This is intentionally a draft.
-- Modeling choice: a function on the interval is represented by a total real function with ContinuousOn.
-- The endpoint order is a separate open obligation, not silently added to the hypotheses.
set_option humanProof.auto false
set_option maxHeartbeats 1500000
example (a b : ℝ) (f : ℝ → ℝ) (y : ℝ)
    (hf : ContinuousOn f (Set.Icc a b))
    (hcases : (((f a) < y ∧ y < (f b)) ∨ ((f a) > y ∧ y > (f b)))) : ∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((f c) = y) := by
  declarative
    have intervalOrder : a ≤ b
    rcases hcases with hforward | hreverse
    · -- U03.01 branch 1
      let g : ℝ → ℝ := fun x => ((f x) - y) -- 02
      have leftSign : ((g a) < 0) -- 03
      have rightSign : ((g b) > 0) -- 04
      have continuousAux : ContinuousOn g (Set.Icc a b) -- X03 explicit conclusion only
      -- Advisory source hint 05: ["Lemma 3.3.7"]; no lemma assumed.
      choose ⟨c, inOpen, atZero⟩ : ∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0) -- X05
      have conditionalValue : (((g c) = 0) → ((f c) = y)) -- 06
      conclude
    · -- U03.07 branch 2
      let g : ℝ → ℝ := fun x => (y - (f x)) -- 08
      have leftSign : ((g a) < 0) -- 09
      have rightSign : ((g b) > 0) -- 10
      have continuousAux : ContinuousOn g (Set.Icc a b) -- X09 explicit conclusion only
      -- Advisory source hint 11: ["Lemma 3.3.7"]; no lemma assumed.
      choose ⟨c, inOpen, atZero⟩ : ∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0) -- X11
      have conditionalValue : (((g c) = 0) → ((f c) = y)) -- 12
      conclude
