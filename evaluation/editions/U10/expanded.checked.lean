import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open Set Filter Topology
open scoped BigOperators
def contractsBetween {X Y : Type} [MetricSpace X] [MetricSpace Y] (u : X → Y) : Prop := ∃ c : ℝ, c < 1 ∧ ∀ x z : X, dist (u x) (u z) ≤ c * dist x z
#record reading (n : ℕ) [NeZero n] (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hf : ContDiffOn ℝ 1 f U) (p : EuclideanSpace ℝ (Fin n)) (hp : p ∈ U) (hinv : (fderiv ℝ f p).IsInvertible) : ∃ V W : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ IsOpen W ∧ p ∈ V ∧ V ⊆ U ∧ f '' V = W ∧ InjOn f V ∧ ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), MapsTo g W V ∧ InvOn g f V W ∧ ContDiffOn ℝ 1 g W ∧ ∀ x ∈ V, fderiv ℝ g (f x) = (fderiv ℝ f x).inverse := by
  declarative
    have step_1 : (fderiv ℝ f p).IsInvertible ↔ LinearMap.det (fderiv ℝ f p).toLinearMap ≠ 0
    Hint "See Figure 8.11."
    Hint "Figure 8.11: Setup of the inverse function theorem in $\\mathbb{R}^n$."
    have step_2 : ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] (u : X → Y), contractsBetween u ↔ ∃ c : ℝ, c < 1 ∧ ∀ x z : X, dist (u x) (u z) ≤ c * dist x z
    let E : Type := EuclideanSpace ℝ (Fin n)
    let contracts : (E → E) → Set E → Prop := fun u S => ∃ c : ℝ, c < 1 ∧ ∀ x ∈ S, ∀ z ∈ S, dist (u x) (u z) ≤ c * dist x z
    have step_3 : ∀ (X : Type) [MetricSpace X] [Nonempty X] [CompleteSpace X] (u : X → X), contractsBetween u → ∃! x : X, u x = x
    Hint "Proof."
    let A : E →L[ℝ] E := fderiv ℝ f p
    let R : E →L[ℝ] E := A.inverse
    have step_4 : ContinuousOn (fderiv ℝ f) U
    choose ⟨V, hV⟩ : ∃ V : Set E, (∃ ρ : ℝ, 0 < ρ ∧ V = Metric.ball p ρ) ∧ V ⊆ U ∧ ∀ x ∈ V, ‖A - fderiv ℝ f x‖ < 1 / (2 * ‖R‖)
    have step_5 : V ⊆ U ∧ IsOpen V ∧ p ∈ V
    have step_6 : ∀ x ∈ V, (fderiv ℝ f x).IsInvertible
    have step_7 : ∀ x ∈ V, ‖ContinuousLinearMap.id ℝ E - R.comp (fderiv ℝ f x)‖ < (1 : ℝ) / 2 ∧ (R.comp (fderiv ℝ f x)).IsInvertible
    let phi : E → E → E := fun y x => x + R (y - f x)
    have step_8 : Function.Injective R
    have step_9 : ∀ y : E, ∀ x ∈ V, phi y x = x ↔ y - f x = 0
    have step_10 : ∀ y : E, ∀ x ∈ V, phi y x = x ↔ f x = y
    have step_11 : ∀ y : E, ∀ x ∈ V, phi y x = x → R (y - f x) = 0
    have step_12 : ∀ y : E, ∀ x ∈ V, HasFDerivAt (phi y) (ContinuousLinearMap.id ℝ E - R.comp (fderiv ℝ f x)) x ∧ ContinuousLinearMap.id ℝ E - R.comp (fderiv ℝ f x) = R.comp (A - fderiv ℝ f x)
    have step_13 : ∀ y : E, ∀ x ∈ V, ‖fderiv ℝ (phi y) x‖ ≤ ‖R‖ * ‖A - fderiv ℝ f x‖ ∧ ‖R‖ * ‖A - fderiv ℝ f x‖ < (1 : ℝ) / 2
    have step_14 : Convex ℝ V
    have step_15 : ∀ x₁ ∈ V, ∀ x₂ ∈ V, segment ℝ x₁ x₂ ⊆ V ∧ ∀ y : E, ∀ z ∈ segment ℝ x₁ x₂, ‖fderiv ℝ (phi y) z‖ < (1 : ℝ) / 2
    have step_16 : ∀ y : E, ∀ x₁ ∈ V, ∀ x₂ ∈ V, ‖phi y x₁ - phi y x₂‖ ≤ (1 : ℝ) / 2 * ‖x₁ - x₂‖
    have step_17 : ∀ y : E, contracts (phi y) V
    Hint "though we so far do not know what is the range of $\\varphi_y$."
    have step_18 : ∀ y : E, IsComplete V → MapsTo (phi y) V V → contracts (phi y) V → ∃! x : E, x ∈ V ∧ phi y x = x
    Hint "We cannot yet apply the fixed point theorem,"
    claim uniqueFixed : ∀ y : E, Set.Subsingleton {x ∈ V | phi y x = x} :=
      have step_19 : ∀ y : E, ∀ x₁ ∈ V, ∀ x₂ ∈ V, phi y x₁ = x₁ → phi y x₂ = x₂ → ‖x₁ - x₂‖ = ‖phi y x₁ - phi y x₂‖ ∧ ‖phi y x₁ - phi y x₂‖ ≤ (1 : ℝ) / 2 * ‖x₁ - x₂‖
      have step_20 : ∀ y : E, ∀ x₁ ∈ V, ∀ x₂ ∈ V, phi y x₁ = x₁ → phi y x₂ = x₂ → x₁ = x₂
      conclude
    have step_21 : ∀ y : E, ∀ x₁ ∈ V, ∀ x₂ ∈ V, phi y x₁ = x₁ → phi y x₂ = x₂ → 0 ≤ (‖x₁ - x₂‖) ∧ (‖x₁ - x₂‖) / 2 ≤ 0 ∧ (‖x₁ - x₂‖) = 0
    have step_22 : ∀ y : E, Set.Subsingleton {x ∈ V | f x = y}
    have step_23 : InjOn f V
    let W : Set E := f '' V
    choose ⟨g, hg⟩ : ∃ g : E → E, MapsTo g W V ∧ InvOn g f V W
    claim openImage : IsOpen W :=
      have step_24 : ∀ y₀ ∈ W, ∃! x₀ : E, x₀ ∈ V ∧ f x₀ = y₀
      let C : E → ℝ → Set E := fun y₀ r => Metric.closedBall (g y₀) r
      have step_25 : ∀ y₀ ∈ W, ∃ r : ℝ, 0 < r ∧ C y₀ r ⊆ V
      have step_26 : ∀ y₀ ∈ W, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (g y₀) ρ ⊆ V ∧ 0 < ρ / 2 ∧ C y₀ (ρ / 2) ⊆ V
      let near : E → ℝ → E → Prop := fun y₀ r y => ‖y - y₀‖ < r / (2 * ‖R‖)
      have step_27 : (∀ y₀ ∈ W, ∃ r : ℝ, 0 < r ∧ C y₀ r ⊆ V ∧ ∀ y : E, near y₀ r y → y ∈ W) → IsOpen W
      have step_28 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → f (g y₀) = y₀ ∧ phi y (g y₀) - g y₀ = R (y - y₀)
      have step_29 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∀ x₁ ∈ C y₀ r, ‖phi y x₁ - (g y₀)‖ ≤ ‖phi y x₁ - phi y (g y₀)‖ + ‖phi y (g y₀) - (g y₀)‖
      have step_30 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∀ x₁ ∈ C y₀ r, ‖phi y x₁ - phi y (g y₀)‖ + ‖phi y (g y₀) - (g y₀)‖ ≤ (1 : ℝ) / 2 * ‖x₁ - (g y₀)‖ + ‖R (y - y₀)‖
      have step_31 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∀ x₁ ∈ C y₀ r, (1 : ℝ) / 2 * ‖x₁ - (g y₀)‖ + ‖R (y - y₀)‖ ≤ (1 : ℝ) / 2 * r + ‖R‖ * ‖y - y₀‖
      have step_32 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∀ x₁ ∈ C y₀ r, (1 : ℝ) / 2 * r + ‖R‖ * ‖y - y₀‖ < (1 : ℝ) / 2 * r + ‖R‖ * (r / (2 * ‖R‖)) ∧ (1 : ℝ) / 2 * r + ‖R‖ * (r / (2 * ‖R‖)) = r
      have step_33 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → MapsTo (phi y) (C y₀ r) (Metric.ball (g y₀) r) ∧ Metric.ball (g y₀) r ⊆ C y₀ r
      have step_34 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → MapsTo (phi y) (C y₀ r) (C y₀ r) ∧ ∀ x ∈ C y₀ r, ∀ z ∈ C y₀ r, ‖phi y x - phi y z‖ ≤ (1 : ℝ) / 2 * ‖x - z‖
      have step_35 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → contracts (phi y) (C y₀ r)
      have step_36 : ∀ S : Set E, IsClosed S → IsComplete S
      have step_37 : ∀ y₀ ∈ W, ∀ r : ℝ, IsComplete (C y₀ r)
      have step_38 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∃ x ∈ C y₀ r, phi y x = x
      have step_39 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → ∀ x ∈ C y₀ r, phi y x = x → f x = y
      have step_40 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → ∀ y : E, near y₀ r y → y ∈ f '' (C y₀ r) ∧ f '' (C y₀ r) ⊆ f '' V ∧ f '' V = W
      have step_41 : ∀ y₀ ∈ W, ∀ r : ℝ, 0 < r → C y₀ r ⊆ V → Metric.ball y₀ (r / (2 * ‖R‖)) ⊆ W
      have step_42 : IsOpen W
      conclude
    claim smoothInverse : ContDiffOn ℝ 1 g W :=
      claim inverseFormula : ∀ x ∈ V, fderiv ℝ g (f x) = (fderiv ℝ f x).inverse :=
        claim diffInverse : ∀ y ∈ W, DifferentiableAt ℝ g y ∧ fderiv ℝ g y = (fderiv ℝ f (g y)).inverse :=
          let valid : E → E → Prop := fun y k => y ∈ W ∧ k ≠ 0 ∧ y + k ∈ W
          have step_43 : BijOn f V W
          have step_44 : ∀ y k : E, valid y k → ∃! x : E, x ∈ V ∧ f x = y
          let inc : E → E → E := fun y k => g (y + k) - g y
          have step_45 : ∀ y k : E, valid y k → ∃! h : E, h ≠ 0 ∧ g y + h ∈ V ∧ f (g y + h) = y + k
          have step_46 : ∀ y k : E, valid y k → f (g y) = y ∧ f ((g y) + (inc y k)) = y + k
          have step_47 : ∀ y k : E, valid y k → g y = (g y) ∧ g (y + k) = (g y) + (inc y k)
          have step_48 : ∀ y k : E, valid y k → (inc y k) = 0 → f ((g y) + (inc y k)) = f (g y) ∧ k = 0 ∧ False
          Hint "See Figure 8.12."
          Hint "Figure 8.12: Proving that $g$ is differentiable."
          have step_49 : ∀ y ∈ W, contracts (phi y) V
          have step_50 : ∀ y k : E, valid y k → phi y ((g y) + (inc y k)) - phi y (g y) = (inc y k) + R (f (g y) - f ((g y) + (inc y k))) ∧ (inc y k) + R (f (g y) - f ((g y) + (inc y k))) = (inc y k) - R k
          have step_51 : ∀ y k : E, valid y k → ‖(inc y k) - R k‖ = ‖phi y ((g y) + (inc y k)) - phi y (g y)‖ ∧ ‖phi y ((g y) + (inc y k)) - phi y (g y)‖ ≤ (1 : ℝ) / 2 * ‖(g y) + (inc y k) - (g y)‖ ∧ (1 : ℝ) / 2 * ‖(g y) + (inc y k) - (g y)‖ = ‖(inc y k)‖ / 2
          have step_52 : ∀ y k : E, valid y k → ‖(inc y k)‖ - ‖R k‖ ≤ (1 : ℝ) / 2 * ‖(inc y k)‖
          have step_53 : ∀ y k : E, valid y k → ‖(inc y k)‖ ≤ 2 * ‖R k‖ ∧ 2 * ‖R k‖ ≤ 2 * ‖R‖ * ‖k‖
          have step_54 : ∀ y k : E, valid y k → 0 < ‖k‖ ∧ ‖(inc y k)‖ / ‖k‖ ≤ 2 * ‖R‖
          have step_55 : ∀ y ∈ W, Tendsto (inc y) (𝓝[≠] (0 : E)) (𝓝 (0 : E))
          have step_56 : ∀ y ∈ W, g y ∈ V ∧ (fderiv ℝ f (g y)).IsInvertible
          let B : E → E →L[ℝ] E := fun y => (fderiv ℝ f (g y)).inverse
          claim candidate : ∀ y ∈ W, HasFDerivAt g (B y) y :=
            have step_57 : ∀ y k : E, valid y k → (B y) ((fderiv ℝ f (g y)) (inc y k)) = (inc y k) ∧ (inc y k) - (B y) k = -((B y) (f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))) ∧ ‖(inc y k) - (B y) k‖ = ‖(B y) (f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖
            have step_58 : ∀ y k : E, valid y k → ‖g (y + k) - g y - (B y) k‖ / ‖k‖ = ‖(inc y k) - (B y) k‖ / ‖k‖
            have step_59 : ∀ y k : E, valid y k → ‖(inc y k) - (B y) k‖ / ‖k‖ = ‖(inc y k) - (B y) (f ((g y) + (inc y k)) - f (g y))‖ / ‖k‖
            have step_60 : ∀ y k : E, valid y k → ‖(inc y k) - (B y) (f ((g y) + (inc y k)) - f (g y))‖ / ‖k‖ = ‖(B y) (f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖k‖
            have step_61 : ∀ y k : E, valid y k → ‖(B y) (f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖k‖ ≤ ‖(B y)‖ * (‖(inc y k)‖ / ‖k‖) * (‖(f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖(inc y k)‖)
            have step_62 : ∀ y k : E, valid y k → ‖(B y)‖ * (‖(inc y k)‖ / ‖k‖) * (‖(f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖(inc y k)‖) ≤ 2 * ‖(B y)‖ * ‖R‖ * (‖(f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖(inc y k)‖)
            have step_63 : ∀ x ∈ V, Tendsto (fun h : E => ‖(f (x + h) - f x - (fderiv ℝ f x) h)‖ / ‖h‖) (𝓝[≠] (0 : E)) (𝓝 (0 : ℝ))
            have step_64 : ∀ y ∈ W, Tendsto (inc y) (𝓝[≠] (0 : E)) (𝓝 (0 : E))
            have step_65 : ∀ y ∈ W, Tendsto (fun k : E => 2 * ‖(B y)‖ * ‖R‖ * (‖(f ((g y) + (inc y k)) - f (g y) - (fderiv ℝ f (g y)) (inc y k))‖ / ‖(inc y k)‖)) (𝓝[≠] (0 : E)) (𝓝 (0 : ℝ))
            have step_66 : ∀ y ∈ W, Tendsto (fun k : E => ‖g (y + k) - g y - (B y) k‖ / ‖k‖) (𝓝[≠] (0 : E)) (𝓝 (0 : ℝ))
            have step_67 : ∀ y ∈ W, HasFDerivAt g (B y) y
            conclude
          have step_68 : ∀ y ∈ W, fderiv ℝ g y = B y
          conclude
        conclude
      have step_69 : DifferentiableOn ℝ g W
      claim smoothFromDerivative : DifferentiableOn ℝ g W ∧ ContinuousOn (fderiv ℝ g) W :=
        have step_70 : ContinuousOn g W ∧ MapsTo g W V
        have step_71 : ContinuousOn (fderiv ℝ f) V
        have step_72 : ContinuousOn (fun X : E →L[ℝ] E => X.inverse) {X : E →L[ℝ] E | X.IsInvertible}
        have step_73 : MapsTo g W V ∧ MapsTo ((fderiv ℝ f) ∘ g) W {X : E →L[ℝ] E | X.IsInvertible}
        have step_74 : (∀ y ∈ W, fderiv ℝ g y = (fderiv ℝ f (g y)).inverse) ∧ ContinuousOn (fderiv ℝ g) W
        conclude
      conclude
    conclude
