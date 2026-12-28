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
      have step_2 : ContinuousOn u (odeSegment x₀ r) ∧ ContinuousOn (odeEval F u) (odeSegment x₀ r)
      have step_3 : ∀ x ∈ odeSegment x₀ r, odeInt F u x₀ x = u x - u x₀ ∧ u x₀ = y₀
    Hint "The idea of our proof is that we try to plug in approximations to a solution to the right-hand side of (6.2) to get better approximations on the left-hand side of (6.2)."
    Hint "We hope that in the end the sequence converges and solves (6.2) and hence (6.1)."
    Hint "The technique below is called Picard iteration,"
    Hint "and the individual functions $f_k$ are called the Picard iterates."
    let I₀ : Set ℝ := {s : ℝ | s + x₀ ∈ I}
    let G : ℝ × ℝ → ℝ := fun z => F (z.1 + x₀,z.2)
    suffices centered : odeLocal I₀ J G 0 y₀
    have step_4 : ∀ (x y : ℝ), G (x-x₀,y) = F (x,y) ∧ x₀ - x₀ = 0
    have step_5 : odeLip I₀ J G L ∧ (∀ s : ℝ, s + x₀ - x₀ = s) ∧ (∀ x : ℝ, x - x₀ + x₀ = x)
    have bounded : BddAbove ((fun z => |G z|) '' Set.prod I₀ J)
    have step_6 : IsCompact (Set.prod I₀ J) ∧ ContinuousOn (fun z => |G z|) (Set.prod I₀ J) ∧ ∃ z ∈ Set.prod I₀ J, ∀ w ∈ Set.prod I₀ J, |G w| ≤ |G z|
    choose ⟨M, hM, Mbound⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x ∈ I₀, ∀ y ∈ J, |G (x,y)| ≤ M
    have step_7 : (∃ y ∈ J, ∃ z ∈ J, y ≠ z) ∧ 0 ≤ L
    choose ⟨α, ha, subI, subJ⟩ : ∃ α : ℝ, 0 < α ∧ Set.Icc (-α) α ⊆ I₀ ∧ odeSegment y₀ α ⊆ J
    have step_8 : ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ Set.Icc (-r) r ⊆ I₀ ∧ odeSegment y₀ s ⊆ J ∧ 0 < min r s ∧ Set.Icc (-(min r s)) (min r s) ⊆ I₀ ∧ odeSegment y₀ (min r s) ⊆ J
    let h : ℝ := min α (α / (M + L * α))
    have step_9 : 0 < M + L*α ∧ 0 < α / (M + L*α) ∧ 0 < h
    let D : Set ℝ := Set.Icc (-h) h
    let Y : Set ℝ := odeSegment y₀ α
    have hD : D ⊆ I₀
    let f₀ : ℝ → ℝ := fun _ => y₀
    have step_10 : ContinuousOn f₀ D ∧ Set.MapsTo f₀ D Y ∧ ∀ x ∈ D, f₀ x = y₀
    let u : ℕ → ℝ → ℝ := odePicard G y₀
    have step_11 : u 0 = f₀
    claim step : ∀ k : ℕ, Set.MapsTo (u k) D Y → ContinuousOn (u k) D → ContinuousOn (u (k+1)) D ∧ Set.MapsTo (u (k+1)) D Y :=
      intro k oldRange
      have step_12 : ∀ t ∈ D, t ∈ I₀ ∧ u k t ∈ J
      have step_13 : Set.MapsTo (fun t => (t,u k t)) D (Set.prod I₀ J)
      claim step_14 : (ContinuousOn (u k) D) → (ContinuousOn (u (k+1)) D ∧ Set.MapsTo (u (k+1)) D Y) :=
        intro oldContinuous
        have integrandContinuous : ContinuousOn (odeEval G (u k)) D
        have step_15 : ContinuousOn (fun t => (t,u k t)) D ∧ ContinuousOn G (Set.prod I₀ J) ∧ ContinuousOn (G ∘ (fun t => (t,u k t))) D
        have recurrence : ∀ x : ℝ, u (k+1) x = y₀ + odeInt G (u k) 0 x
        have step_16 : ContinuousOn (u (k+1)) D
        claim nextRange : Set.MapsTo (u (k+1)) D Y :=
          intro x hx
          have step_17 : |u (k+1) x - y₀| = |odeInt G (u k) 0 x|
          have step_18 : |odeInt G (u k) 0 x| ≤ M * |x| ∧ M * |x| ≤ M*h ∧ M*h ≤ M*(α/(M+L*α)) ∧ M*(α/(M+L*α)) ≤ α
          have step_19 : x < 0 → odeInt G (u k) 0 x = -odeInt G (u k) x 0 ∧ |odeInt G (u k) x 0| ≤ M * |x|
          have step_20 : y₀ - α ≤ u (k+1) x ∧ u (k+1) x ≤ y₀ + α
        conclude
    have iterate : ∀ (k : ℕ) (x : ℝ), u (k+1) x = y₀ + odeInt G (u k) 0 x
    have iterates : ∀ k : ℕ, ContinuousOn (u k) D ∧ Set.MapsTo (u k) D Y
    have step_21 : ∀ w : ℝ → ℝ, ContinuousOn w D → Set.MapsTo w D J → (∀ x ∈ D, w x = y₀ + odeInt G w 0 x) → odeSol D J G 0 y₀ w
    claim hasLimit : ∃ v : ℝ → ℝ, odeUniform D u v :=
      have step_22 : ∀ (n k : ℕ) (t : ℝ), t ∈ D → |odeEval G (u n) t - odeEval G (u k) t| ≤ L * |u n t - u k t| ∧ L * |u n t - u k t| ≤ L * odeDist D (u n) (u k)
      have step_23 : ∀ n k : ℕ, odeDist D (u n) (u k) = sSup ((fun t => |u n t - u k t|) '' D)
      have step_24 : IsCompact D ∧ ∀ n k : ℕ, ContinuousOn (fun t => |u n t - u k t|) D ∧ BddAbove ((fun t => |u n t - u k t|) '' D)
      have step_25 : ∀ x ∈ D, |x| ≤ h ∧ h ≤ α / (M + L*α)
      have step_26 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |u (n+1) x - u (k+1) x| = |odeInt G (u n) 0 x - odeInt G (u k) 0 x|
      have step_27 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |odeInt G (u n) 0 x - odeInt G (u k) 0 x| = |odeDiffInt G (u n) (u k) x|
      have step_28 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → |odeDiffInt G (u n) (u k) x| ≤ L * odeDist D (u n) (u k) * |x|
      have step_29 : ∀ (n k : ℕ) (x : ℝ), x ∈ D → L * odeDist D (u n) (u k) * |x| ≤ (L*α/(M+L*α)) * odeDist D (u n) (u k)
      have step_30 : ∀ (n k : ℕ) (x : ℝ), (y₀ + odeInt G (u n) 0 x) - (y₀ + odeInt G (u k) 0 x) = odeInt G (u n) 0 x - odeInt G (u k) 0 x ∧ ∀ t ∈ D, |odeEval G (u n) t - odeEval G (u k) t| ≤ L * odeDist D (u n) (u k)
      let C : ℝ := L * α / (M + L * α)
      have step_31 : C < 1
      have step_32 : 0 ≤ L*α ∧ L*α < M + L*α ∧ 0 ≤ C ∧ C < 1
      have contraction : ∀ n k : ℕ, odeDist D (u (n+1)) (u (k+1)) ≤ C * odeDist D (u n) (u k)
      have step_33 : ∀ n k : ℕ, k ≤ n ∨ n ≤ k
      have step_34 : ∀ n k : ℕ, odeDist D (u n) (u k) = odeDist D (u k) (u n)
      have step_35 : ∀ n k : ℕ, k ≤ n → odeDist D (u n) (u k) ≤ C^k * odeDist D (u (n-k)) (u 0)
      have step_36 : ∀ n k j : ℕ, j ≤ k → k ≤ n → odeDist D (u n) (u k) ≤ C^j * odeDist D (u (n-j)) (u (k-j))
      have step_37 : ∀ (n k : ℕ) (x : ℝ), k ≤ n → x ∈ D → |u (n-k) x - u 0 x| = |u (n-k) x - y₀| ∧ |u (n-k) x - y₀| ≤ α
      have step_38 : ∀ n k : ℕ, k ≤ n → odeDist D (u n) (u k) ≤ C^k * odeDist D (u (n-k)) (u 0) ∧ C^k * odeDist D (u (n-k)) (u 0) ≤ C^k * α
      have step_39 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, C^m * α < ε
      have step_40 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k ≥ N, odeDist D (u n) (u k) ≤ C^(min n k) * α ∧ C^(min n k) * α < ε
      have step_41 : odeCauchy D u
    choose ⟨f, limitOnD⟩ : ∃ f : ℝ → ℝ, odeUniform D u f
    have step_42 : ContinuousOn f D
    have step_43 : Set.MapsTo f D Y
    have step_44 : IsClosed Y ∧ ∀ x ∈ D, odeConverges (fun n => u n x) (f x) ∧ f x ∈ Y
    claim integralEquation : ∀ x ∈ D, f x = y₀ + odeInt G f 0 x :=
      have step_45 : ∀ n : ℕ, ∀ t ∈ D, |odeEval G (u n) t - odeEval G f t| ≤ L * |u n t - f t| ∧ L * |u n t - f t| ≤ L * odeDist D (u n) f
      have step_46 : odeConverges (fun n => odeDist D (u n) f) 0 ∧ odeUniform D (fun n => odeEval G (u n)) (odeEval G f)
      have step_47 : odeConverges (fun n => L * odeDist D (u n) f) 0 ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ D, |odeEval G (u n) t - odeEval G f t| < ε
      intro x hx
      have step_48 : odeUniform (Set.Icc (min 0 x) (max 0 x)) (fun n => odeEval G (u n)) (odeEval G f)
      have step_49 : Set.Icc (min 0 x) (max 0 x) ⊆ D
      have step_50 : y₀ + odeInt G f 0 x = y₀ + odeInt G (fun t => odeLim (fun n => u n t)) 0 x
      have step_51 : y₀ + odeInt G (fun t => odeLim (fun n => u n t)) 0 x = y₀ + ∫ t in (0 : ℝ)..x, odeLim (fun n => odeEval G (u n) t)
      have step_52 : y₀ + (∫ t in (0 : ℝ)..x, odeLim (fun n => odeEval G (u n) t)) = odeLim (fun n => y₀ + odeInt G (u n) 0 x)
      have step_53 : odeLim (fun n => y₀ + odeInt G (u n) 0 x) = odeLim (fun n => u (n+1) x) ∧ odeLim (fun n => u (n+1) x) = f x
      have step_54 : odeConverges (fun n => u n x) (f x) ∧ odeConverges (fun n => u (n+1) x) (f x)
    have step_55 : ∀ x ∈ D, HasDerivWithinAt f (G (x,f x)) D x
    have step_56 : ContinuousOn (odeEval G f) D
    have step_57 : f 0 = y₀
    have step_58 : odeInt G f 0 0 = 0
    claim uniqueness : ∀ g : ℝ → ℝ, odeSol D J G 0 y₀ g → Set.EqOn g f D :=
      intro g hg
      have step_59 : ∀ x ∈ D, g x = y₀ + odeInt G g 0 x
      have step_60 : ∀ t ∈ D, |odeEval G f t - odeEval G g t| ≤ L * odeDist D f g
      have step_61 : ∀ x ∈ D, |f x - g x| = |y₀ + odeInt G f 0 x - (y₀ + odeInt G g 0 x)|
      have step_62 : ∀ x ∈ D, |y₀ + odeInt G f 0 x - (y₀ + odeInt G g 0 x)| = |odeDiffInt G f g x|
      have step_63 : ∀ x ∈ D, |odeDiffInt G f g x| ≤ L * odeDist D f g * |x| ∧ L * odeDist D f g * |x| ≤ L * h * odeDist D f g ∧ L * h * odeDist D f g ≤ L * α / (M + L * α) * odeDist D f g
      have step_64 : Set.MapsTo f D J ∧ Set.MapsTo g D J ∧ ∀ t ∈ D, |odeEval G f t - odeEval G g t| ≤ L * |f t - g t|
      let C : ℝ := L * α / (M + L*α)
      have step_65 : C < 1
      have step_66 : odeDist D f g ≤ C * odeDist D f g
      have step_67 : (1 - C) * odeDist D f g ≤ 0 ∧ 0 < 1 - C ∧ 0 ≤ odeDist D f g
      have step_68 : odeDist D f g = 0
      have step_69 : ∀ x ∈ D, 0 ≤ |f x - g x| ∧ |f x - g x| ≤ odeDist D f g ∧ odeDist D f g = 0
      have step_70 : Set.EqOn g f D
    conclude
