import HumanProof
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 1500000
example (a : ℝ) (b : ℝ) (f : ℝ → ℝ) (cnl1 : (ContinuousOn f (Set.Icc a b))) (y : ℝ) (cnl2 : (((f a) < y ∧ y < (f b)) ∨ ((f a) > y ∧ y > (f b)))) : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((f c) = y)) := by
  declarative
    Hint "The theorem says that a continuous function on a closed interval achieves all the values between the values at the endpoints."
    have cnl3 : a ≤ b -- interval convention left open
    rcases cnl2 with cnl4 | cnl5
    ·
      let g : ℝ → ℝ := fun x => ((f x) - y)
      have cnl6 : ((g a) < 0)
      have cnl7 : ((g b) > 0)
      have cnl8 : (ContinuousOn f (Set.Icc a b))
      have cnl9 : (ContinuousOn (fun x : ℝ => y) (Set.Icc a b))
      have cnl10 : (ContinuousOn g (Set.Icc a b))
      have cnl11 : ((g a) = ((f a) - y) ∧ ((f a) - y) < 0)
      have cnl12 : ((g b) = ((f b) - y) ∧ ((f b) - y) > 0)
      choose ⟨c, cnl13, cnl14⟩ : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0))
      have cnl15 : (((g c) = 0) → ((f c) = y))
      have cnl16 : (0 = (g c) ∧ (g c) = ((f c) - y))
      have cnl17 : (y = (f c))
      have cnl18 : ((f c) = y)
      have cnl19 : (c ∈ (Set.Ioo a b))
      conclude
    ·
      let g : ℝ → ℝ := fun x => (y - (f x))
      have cnl20 : ((g a) < 0)
      have cnl21 : ((g b) > 0)
      have cnl22 : (ContinuousOn (fun x : ℝ => y) (Set.Icc a b))
      have cnl23 : (ContinuousOn f (Set.Icc a b))
      have cnl24 : (ContinuousOn g (Set.Icc a b))
      have cnl25 : ((g a) = (y - (f a)) ∧ (y - (f a)) < 0)
      have cnl26 : ((g b) = (y - (f b)) ∧ (y - (f b)) > 0)
      choose ⟨c, cnl27, cnl28⟩ : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0))
      have cnl29 : (((g c) = 0) → ((f c) = y))
      have cnl30 : (0 = (g c) ∧ (g c) = (y - (f c)))
      have cnl31 : ((f c) = y)
      conclude
