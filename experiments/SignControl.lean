import HumanProof
open scoped HumanProof

-- A generated control for the first endpoint in the forward branch.
theorem signControl (a b : ℝ) (f : ℝ → ℝ) (y : ℝ)
    (h : ((f a) < y ∧ y < (f b))) : ((f a) - y) < 0 := by
  declarative
    let g : ℝ → ℝ := fun x => ((f x) - y)
    have leftSign : ((g a) < 0) using [sub_neg.mpr h.1]
    conclude
#print axioms signControl
