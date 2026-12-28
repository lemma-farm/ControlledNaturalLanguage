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
      have cnl9 : (ContinuousOn g (Set.Icc a b))
      have cnl10 : ((g a) = ((f a) - y) ∧ ((f a) - y) < 0)
      have cnl11 : ((g b) = ((f b) - y) ∧ ((f b) - y) > 0)
      choose ⟨c, cnl12, cnl13⟩ : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0))
      have cnl14 : (((g c) = 0) → ((f c) = y))
      have cnl15 : (0 = (g c) ∧ (g c) = ((f c) - y))
      have cnl16 : (y = (f c))
      have cnl17 : ((f c) = y)
      conclude
    ·
      let g : ℝ → ℝ := fun x => (y - (f x))
      have cnl18 : ((g a) < 0)
      have cnl19 : ((g b) > 0)
      have cnl20 : (ContinuousOn (fun x : ℝ => y) (Set.Icc a b))
      have cnl21 : (ContinuousOn g (Set.Icc a b))
      have cnl22 : ((g a) = (y - (f a)) ∧ (y - (f a)) < 0)
      have cnl23 : ((g b) = (y - (f b)) ∧ (y - (f b)) > 0)
      choose ⟨c, cnl24, cnl25⟩ : (∃ c : ℝ, (c ∈ (Set.Ioo a b)) ∧ ((g c) = 0))
      have cnl26 : (((g c) = 0) → ((f c) = y))
      have cnl27 : (0 = (g c) ∧ (g c) = (y - (f c)))
      have cnl28 : ((f c) = y)
      conclude
