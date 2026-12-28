import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open Set MeasureTheory Classical
def odeIsInterval (D : Set ℝ) : Prop := ∃ a b : ℝ, a ≤ b ∧ D = Set.Icc a b
def odeSegment (c r : ℝ) : Set ℝ := Set.Icc (c - r) (c + r)
def odeLip (D E : Set ℝ) (G : ℝ × ℝ → ℝ) (K : ℝ) : Prop := ∀ x ∈ D, ∀ y ∈ E, ∀ z ∈ E, |G (x,y) - G (x,z)| ≤ K * |y-z|
def odeSol (D E : Set ℝ) (G : ℝ × ℝ → ℝ) (c v : ℝ) (u : ℝ → ℝ) : Prop := Set.MapsTo u D E ∧ u c = v ∧ ∀ x ∈ D, HasDerivWithinAt u (G (x,u x)) D x
def odeLocal (D E : Set ℝ) (G : ℝ × ℝ → ℝ) (c v : ℝ) : Prop := ∃ r : ℝ, 0 < r ∧ odeSegment c r ⊆ D ∧ ∃ u : ℝ → ℝ, odeSol (odeSegment c r) E G c v u ∧ ∀ w : ℝ → ℝ, odeSol (odeSegment c r) E G c v w → Set.EqOn w u (odeSegment c r)
def odeEval (G : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := G (t,u t)
def odeInt (G : ℝ × ℝ → ℝ) (u : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ t in c..x, odeEval G u t
def odeDiffInt (G : ℝ × ℝ → ℝ) (u v : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (odeEval G u t - odeEval G v t)
def odeDist (D : Set ℝ) (u v : ℝ → ℝ) : ℝ := sSup ((fun t => |u t - v t|) '' D)
def odeUniform (D : Set ℝ) (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ D, |u n x - f x| < ε
def odeCauchy (D : Set ℝ) (u : ℕ → ℝ → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, ∀ x ∈ D, |u n x - u k x| < ε
def odeConverges (u : ℕ → ℝ) (c : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |u n - c| < ε
def odeLim (u : ℕ → ℝ) : ℝ := sSup {v : ℝ | odeConverges u v}
def odePicard (G : ℝ × ℝ → ℝ) (v : ℝ) (n : ℕ) : ℝ → ℝ := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => v) (fun _ u x => v + odeInt G u 0 x) n
#record reading (I J : Set ℝ) (hI : odeIsInterval I) (hJ : odeIsInterval J) (x₀ y₀ : ℝ) (hpoint : x₀ ∈ interior I ∧ y₀ ∈ interior J) (F : ℝ × ℝ → ℝ) (hF : ContinuousOn F (Set.prod I J)) (hLip : ∃ L : ℝ, odeLip I J F L) : odeLocal I J F x₀ y₀ := by
  declarative
    let openI : Set ℝ := interior I
    let openJ : Set ℝ := interior J
    choose ⟨L, hL⟩ : ∃ L : ℝ, odeLip I J F L
    claim integralForm : ∀ r : ℝ, 0 < r → odeSegment x₀ r ⊆ I → ∀ u : ℝ → ℝ, odeSol (odeSegment x₀ r) J F x₀ y₀ u → ∀ x ∈ odeSegment x₀ r, u x = y₀ + odeInt F u x₀ x :=
      intro r hr hsub u hu
      have integrated : ∀ x ∈ odeSegment x₀ r, odeInt F u x₀ x = u x - u x₀
      have step_1 : ∀ x ∈ odeSegment x₀ r, u x = y₀ + odeInt F u x₀ x
    Hint "The idea of our proof is that we try to plug in approximations to a solution to the right-hand side of (6.2) to get better approximations on the left-hand side of (6.2)."
    Hint "We hope that in the end the sequence converges and solves (6.2) and hence (6.1)."
    Hint "The technique below is called Picard iteration,"
    Hint "and the individual functions $f_k$ are called the Picard iterates."
    let I₀ : Set ℝ := {s : ℝ | s + x₀ ∈ I}
    let G : ℝ × ℝ → ℝ := fun z => F (z.1 + x₀,z.2)
    suffices centered : odeLocal I₀ J G 0 y₀
    have bounded : BddAbove ((fun z => |G z|) '' Set.prod I₀ J)
    choose ⟨M, hM, Mbound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ I₀, ∀ y ∈ J, |G (x,y)| ≤ M
    choose ⟨α, ha, subI, subJ⟩ : ∃ α : ℝ, 0 < α ∧ Set.Icc (-α) α ⊆ I₀ ∧ odeSegment y₀ α ⊆ J
    let h : ℝ := min α (α / (M + L * α))
    let D : Set ℝ := Set.Icc (-h) h
    let Y : Set ℝ := odeSegment y₀ α
    have hD : D ⊆ I₀
    let f₀ : ℝ → ℝ := fun _ => y₀
    let u : ℕ → ℝ → ℝ := odePicard G y₀
    have step_2 : u 0 = f₀
    claim step : ∀ k : ℕ, Set.MapsTo (u k) D Y → ContinuousOn (u k) D → ContinuousOn (u (k+1)) D ∧ Set.MapsTo (u (k+1)) D Y :=
      intro k oldRange
      have step_3 : ∀ t ∈ D, t ∈ I₀ ∧ u k t ∈ J
      claim step_4 : (ContinuousOn (u k) D) → (ContinuousOn (u (k+1)) D ∧ Set.MapsTo (u (k+1)) D Y) :=
        intro oldContinuous
        have integrandContinuous : ContinuousOn (odeEval G (u k)) D
        have recurrence : ∀ x : ℝ, u (k+1) x = y₀ + odeInt G (u k) 0 x
        have step_5 : ContinuousOn (u (k+1)) D
        claim nextRange : Set.MapsTo (u (k+1)) D Y :=
          intro x hx
          have step_6 : |u (k+1) x - y₀| = |odeInt G (u k) 0 x|
          have step_7 : |odeInt G (u k) 0 x| ≤ M * |x| ∧ M * |x| ≤ M*h ∧ M*h ≤ M*(α/(M+L*α)) ∧ M*(α/(M+L*α)) ≤ α
        conclude
    have iterate : ∀ (k : ℕ) (x : ℝ), u (k+1) x = y₀ + odeInt G (u k) 0 x
    have iterates : ∀ k : ℕ, ContinuousOn (u k) D ∧ Set.MapsTo (u k) D Y
    have step_8 : ∀ w : ℝ → ℝ, ContinuousOn w D → Set.MapsTo w D J → (∀ x ∈ D, w x = y₀ + odeInt G w 0 x) → odeSol D J G 0 y₀ w
    claim hasLimit : ∃ v : ℝ → ℝ, odeUniform D u v :=
      have step_9 : ∀ (n k : ℕ) (t : ℝ), t ∈ D → |odeEval G (u n) t - odeEval G (u k) t| ≤ L * |u n t - u k t| ∧ L * |u n t - u k t| ≤ L * odeDist D (u n) (u k)
      have step_10 : ∀ n k : ℕ, odeDist D (u n) (u k) = sSup ((fun t => |u n t - u k t|) '' D)
      have step_11 : ∀ x ∈ D, |x| ≤ h ∧ h ≤ α / (M + L*α)
      have step_12 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |u (n+1) x - u (k+1) x| = |odeInt G (u n) 0 x - odeInt G (u k) 0 x|
      have step_13 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |odeInt G (u n) 0 x - odeInt G (u k) 0 x| = |odeDiffInt G (u n) (u k) x|
      have step_14 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |odeDiffInt G (u n) (u k) x| ≤ L * odeDist D (u n) (u k) * |x|
      have step_15 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → L * odeDist D (u n) (u k) * |x| ≤ (L*α/(M+L*α)) * odeDist D (u n) (u k)
      let C : ℝ := L * α / (M + L * α)
      have step_16 : C < 1
      have contraction : ∀ n k : ℕ, odeDist D (u (n+1)) (u (k+1)) ≤ C * odeDist D (u n) (u k)
      have step_17 : ∀ n k : ℕ, k ≤ n ∨ n ≤ k
      have step_18 : ∀ n k : ℕ, k ≤ n → odeDist D (u n) (u k) ≤ C^k * odeDist D (u (n-k)) (u 0)
      have step_19 : ∀ (n k : ℕ) (x : ℝ), k ≤ n → x ∈ D → |u (n-k) x - u 0 x| = |u (n-k) x - y₀| ∧ |u (n-k) x - y₀| ≤ α
      have step_20 : ∀ n k : ℕ, k ≤ n → odeDist D (u n) (u k) ≤ C^k * odeDist D (u (n-k)) (u 0) ∧ C^k * odeDist D (u (n-k)) (u 0) ≤ C^k * α
      have step_21 : odeCauchy D u
    choose ⟨f, limitOnD⟩ : ∃ f : ℝ → ℝ, odeUniform D u f
    have step_22 : ContinuousOn f D
    have step_23 : Set.MapsTo f D Y
    claim integralEquation : ∀ x ∈ D, f x = y₀ + odeInt G f 0 x :=
      have step_24 : ∀ n : ℕ, ∀ t ∈ D, |odeEval G (u n) t - odeEval G f t| ≤ L * |u n t - f t| ∧ L * |u n t - f t| ≤ L * odeDist D (u n) f
      have step_25 : odeConverges (fun n => odeDist D (u n) f) 0 ∧ odeUniform D (fun n => odeEval G (u n)) (odeEval G f)
      intro x hx
      have step_26 : odeUniform (Set.Icc (min 0 x) (max 0 x)) (fun n => odeEval G (u n)) (odeEval G f)
      have step_27 : y₀ + odeInt G f 0 x = y₀ + odeInt G (fun t => odeLim (fun n => u n t)) 0 x
      have step_28 : y₀ + odeInt G (fun t => odeLim (fun n => u n t)) 0 x = y₀ + ∫ t in (0 : ℝ)..x, odeLim (fun n => odeEval G (u n) t)
      have step_29 : y₀ + (∫ t in (0 : ℝ)..x, odeLim (fun n => odeEval G (u n) t)) = odeLim (fun n => y₀ + odeInt G (u n) 0 x)
      have step_30 : odeLim (fun n => y₀ + odeInt G (u n) 0 x) = odeLim (fun n => u (n+1) x) ∧ odeLim (fun n => u (n+1) x) = f x
    have step_31 : ∀ x ∈ D, HasDerivWithinAt f (G (x,f x)) D x
    have step_32 : f 0 = y₀
    claim uniqueness : ∀ g : ℝ → ℝ, odeSol D J G 0 y₀ g → Set.EqOn g f D :=
      intro g hg
      have step_33 : ∀ t ∈ D, |odeEval G f t - odeEval G g t| ≤ L * odeDist D f g
      have step_34 : ∀ x ∈ D, |f x - g x| = |y₀ + odeInt G f 0 x - (y₀ + odeInt G g 0 x)|
      have step_35 : ∀ x ∈ D, |y₀ + odeInt G f 0 x - (y₀ + odeInt G g 0 x)| = |odeDiffInt G f g x|
      have step_36 : ∀ x ∈ D, |odeDiffInt G f g x| ≤ L * odeDist D f g * |x| ∧ L * odeDist D f g * |x| ≤ L * h * odeDist D f g ∧ L * h * odeDist D f g ≤ L * α / (M + L * α) * odeDist D f g
      let C : ℝ := L * α / (M + L*α)
      have step_37 : C < 1
      have step_38 : odeDist D f g ≤ C * odeDist D f g
      have step_39 : odeDist D f g = 0
      have step_40 : Set.EqOn g f D
    conclude
