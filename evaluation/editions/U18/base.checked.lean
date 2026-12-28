import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators
def complexApprox (a b : ℝ) (f : ℝ → ℂ) : Prop := ∃ P : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x : ℂ)) f atTop (Icc a b) ∧ ((∀ x ∈ Icc a b, (f x).im = 0) → ∀ n k : ℕ, ((P n).coeff k).im = 0)
def realApprox (a b : ℝ) (f : ℝ → ℝ) : Prop := ∃ P : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n x => (P n).eval x) f atTop (Icc a b)
def functionAlgebra (K : Type) [Field K] {B : Type} [Add B] [Mul B] [SMul K B] (A : Set B) : Prop := (∀ f ∈ A, ∀ g ∈ A, f + g ∈ A) ∧ (∀ f ∈ A, ∀ g ∈ A, f * g ∈ A) ∧ ∀ c : K, ∀ g ∈ A, c • g ∈ A
def separatesOn {Y K : Type} (A : Set (Y → K)) : Prop := ∀ x y : Y, x ≠ y → ∃ f ∈ A, f x ≠ f y
def neverZeroTogether {Y K : Type} [Zero K] (A : Set (Y → K)) : Prop := ∀ x : Y, ∃ f ∈ A, f x ≠ 0
def restrictedPolys (a b : ℝ) : Set C(↥(Set.Icc a b), ℝ) := {f | ∃ p : Polynomial ℝ, ∀ x : ↥(Set.Icc a b), f x = p.eval x.val}
def restrictedComplexPolys (a b : ℝ) : Set C(↥(Set.Icc a b), ℂ) := {f | ∃ p : Polynomial ℂ, ∀ x : ↥(Set.Icc a b), f x = p.eval (x.val : ℂ)}
def ratPolys (a b : ℝ) : Set C(↥(Set.Icc a b), ℝ) := {f | ∃ p : Polynomial ℚ, ∀ x : ↥(Set.Icc a b), f x = (p.map (algebraMap ℚ ℝ)).eval x.val}
def hasCountableDense (Y : Type) [TopologicalSpace Y] : Prop := ∃ S : Set Y, S.Countable ∧ Dense S
def solvesODE (d : ℕ) (b : Fin (d + 1) → ℝ → ℂ) (r u : ℝ → ℂ) : Prop := ContDiff ℝ d u ∧ ∀ x : ℝ, ∑ i, b i x * iteratedDeriv i.val u x = r x
def peakFamily (Q : ℕ → ℝ → ℝ) : Prop := (∀ n : ℕ, (∫ t in (-1 : ℝ)..1, Q n t) = 1 ∧ ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ Q n t) ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto (fun n => (∫ t in (-1 : ℝ)..(-δ), Q n t) + ∫ t in δ..1, Q n t) atTop (𝓝 0)
def cosineFamily : Set (ℝ → ℝ) := {f | ∃ (k : ℕ) (a : ℕ → ℝ), ∀ t : ℝ, f t = a 0 + ∑ j ∈ Finset.Icc 1 k, a j * Real.cos (j * t)}
#record reading (X : Type) [MetricSpace X] [CompactSpace X] (A : Set C(X, ℝ)) : functionAlgebra ℝ A → (∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y) → (∀ x : X, ∃ f ∈ A, f x ≠ 0) → closure A = Set.univ := by
  declarative
    claim weierstrass : ∀ (a b : ℝ) (f : ℝ → ℂ), a ≤ b → ContinuousOn f (Icc a b) → complexApprox a b f :=
      intro a b f hab hf
      let g₀ : ℝ → ℂ := fun x => f ((b - a) * x + a) - f a - (x : ℂ) * (f b - f a)
      have step_1 : a < b → complexApprox 0 1 g₀ → complexApprox a b f
      have step_2 : a < b → ∀ P : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x : ℂ)) g₀ atTop (Icc (0 : ℝ) 1) → ∃ R : ℕ → Polynomial ℂ, (∀ (n : ℕ) (t : ℝ), (R n).eval (t : ℂ) = (P n).eval (((t - a) / (b - a) : ℝ) : ℂ) + f a + (((t - a) / (b - a) : ℝ) : ℂ) * (f b - f a)) ∧ TendstoUniformlyOn (fun n (x : ℝ) => (R n).eval (x : ℂ)) f atTop (Icc a b)
      have step_3 : g₀ 0 = 0 ∧ g₀ 1 = 0
      let g : ℝ → ℂ := fun x => if 0 ≤ x ∧ x ≤ 1 then g₀ x else 0
      have step_4 : Continuous g
      let c : ℕ → ℝ := fun n => (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n)⁻¹
      let q : ℕ → ℝ → ℝ := fun n x => c n * (1 - x ^ 2) ^ n
      have step_5 : ∀ n : ℕ, 1 ≤ n → (∫ x in (-1 : ℝ)..1, q n x) = 1
      Hint "See Figure 11.8."
      Hint "Figure 11.8: Plot of the approximate delta functions $q_n$ on $[-1,1]$ for $n=5,10,15,20,\\ldots,100$ with higher $n$ in lighter shade."
      have step_6 : ∀ n : ℕ, 1 ≤ n → (∀ t ∈ Icc (-1 : ℝ) 1, q n t ≤ q n 0) ∧ q n 0 < q (n + 1) 0 ∧ (∫ x in (-1 : ℝ)..1, q n x) = 1
      have step_7 : peakFamily q
      let p : ℕ → ℝ → ℂ := fun n x => ∫ t in (0 : ℝ)..1, g t * (q n (x - t) : ℂ)
      have step_8 : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (Icc (0 : ℝ) 1), p n x = ∫ t : ℝ, g t * (q n (x - t) : ℂ)
      have step_9 : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (Icc (0 : ℝ) 1), (∫ t in (x - 1)..(x + 1), q n (x - t)) = 1 ∧ p n x = ∫ t in (x - 1)..(x + 1), g t * (q n (x - t) : ℂ)
      Hint "See Figure 11.9."
      Hint "Figure 11.9: For $x=0.3$, the plot of $q_{100}(x-t)$ (light gray peak centered at $x$), some continuous function $g(t)$ (the jagged line) and the product $g(t)q_{100}(x-t)$ (the bold line)."
      have step_10 : ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto (fun n => ∫ t in (-δ)..δ, q n t) atTop (𝓝 1)
      have step_11 : ∀ x ∈ (Icc (0 : ℝ) 1), Tendsto (fun n => p n x) atTop (𝓝 (g x))
      have step_12 : ∀ u : ℝ → ℝ, Continuous u → Tendsto (fun n => ∫ t in (-1 : ℝ)..1, u t * q n t) atTop (𝓝 (u 0))
      have step_13 : ∀ P : ℕ → Polynomial ℝ, peakFamily (fun n t => (P n).eval t) → TendstoUniformlyOn (fun n (x : ℝ) => ∫ t in (0 : ℝ)..1, g t * Complex.ofReal ((P n).eval (x - t))) g atTop (Icc (0 : ℝ) 1)
      Hint "These just happen to be the simplest ones."
      have step_14 : ∀ x ∈ (Icc (0 : ℝ) 1), ∀ t : ℝ, g t ≠ 0 → |x - t| ≤ 1
      choose ⟨coeff, hcoeff⟩ : ∃ coeff : ℕ → ℕ → Polynomial ℝ, ∀ n : ℕ, (∀ x t : ℝ, q n (x - t) = ∑ k ∈ Finset.range (2 * n + 1), (coeff n k).eval t * x ^ k) ∧ ∀ k : ℕ, IntervalIntegrable (fun t => (coeff n k).eval t) volume 0 1
      let coefP : ℕ → ℕ → ℂ := fun n k => ∫ t in (0 : ℝ)..1, g t * Complex.ofReal ((coeff n k).eval t)
      have step_15 : ∀ (n : ℕ) (x : ℝ), p n x = ∑ k ∈ Finset.range (2 * n + 1), coefP n k * (x : ℂ) ^ k
      have step_16 : ∀ x : ℝ, (∫ t, g t ∂Measure.dirac x) = g x
      have step_17 : ∀ n : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ 2 * n ∧ ∀ x : ℝ, p n x = P.eval (x : ℂ)
      have step_18 : (∀ t : ℝ, (g t).im = 0) → (∀ (n k : ℕ) (t : ℝ), (g t * Complex.ofReal ((coeff n k).eval t)).im = 0) ∧ (∀ n k, (coefP n k).im = 0) ∧ ∀ n : ℕ, ∃ P : Polynomial ℝ, ∀ x : ℝ, p n x = Complex.ofReal (P.eval x)
      claim uniformKernel : TendstoUniformlyOn p g atTop (Icc (0 : ℝ) 1) :=
        have step_19 : ∀ x ∈ (Icc (0 : ℝ) 1), 1 - x ≤ 1 - x ^ 2
        have step_20 : ∀ n : ℕ, 1 ≤ n → (c n)⁻¹ = (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) ∧ (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ n) = 2 * (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n) ∧ 2 * (∫ x in (0 : ℝ)..1, (1 - x ^ 2) ^ n) ≥ 2 * (∫ x in (0 : ℝ)..1, (1 - x) ^ n) ∧ 2 * (∫ x in (0 : ℝ)..1, (1 - x) ^ n) = 2 / ((n : ℝ) + 1)
        have step_21 : ∀ n : ℕ, 1 ≤ n → c n ≤ ((n : ℝ) + 1) / 2 ∧ ((n : ℝ) + 1) / 2 ≤ n
        have step_22 : ∀ n : ℕ, 1 ≤ n → MonotoneOn (q n) (Icc (-1 : ℝ) 0) ∧ AntitoneOn (q n) (Icc (0 : ℝ) 1) ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → q n x ≤ c n * (1 - δ ^ 2) ^ n ∧ c n * (1 - δ ^ 2) ^ n ≤ n * (1 - δ ^ 2) ^ n
        have step_23 : ∀ δ : ℝ, 0 < δ → δ < 1 → Tendsto (fun n : ℕ => (n : ℝ) * (1 - δ ^ 2) ^ n) atTop (𝓝 0)
        have step_24 : (∀ (n : ℕ) (t : ℝ), q n t = q n (-t)) ∧ ∀ t : ℝ, t ∉ (Icc (0 : ℝ) 1) → g t = 0
        have step_25 : ∀ n : ℕ, 1 ≤ n → ∀ x ∈ (Icc (0 : ℝ) 1), p n x = (∫ t in (-x)..(1 - x), g (x + t) * (q n (-t) : ℂ)) ∧ (∫ t in (-x)..(1 - x), g (x + t) * (q n (-t) : ℂ)) = (∫ t in (-1 : ℝ)..1, g (x + t) * (q n t : ℂ))
        claim eventualError : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ (Icc (0 : ℝ) 1), ‖p n x - g x‖ < ε :=
          intro ε hε
          have step_26 : IsCompact (Icc (-1 : ℝ) 2) ∧ ContinuousOn g (Icc (-1 : ℝ) 2) ∧ UniformContinuousOn g (Icc (-1 : ℝ) 2)
          choose ⟨δ, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 2, ∀ y ∈ Icc (-1 : ℝ) 2, |x - y| < δ → ‖g x - g y‖ < ε / 2
          choose ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, ‖g x‖ ≤ M
          choose ⟨N, hN⟩ : ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, 4 * M * n * (1 - δ ^ 2) ^ n < ε / 2
          have step_27 : ∀ n : ℕ, 1 ≤ n → (∫ x in (-1 : ℝ)..1, q n x) = 1 ∧ ∀ t ∈ (Icc (-1 : ℝ) 1), 0 ≤ q n t
          claim bound : ∀ n ≥ N, ∀ x ∈ (Icc (0 : ℝ) 1), ‖p n x - g x‖ < ε :=
            intro n hn x hx
            let err : ℝ → ℝ := fun t => ‖g (x + t) - g x‖ * q n t
            have step_28 : ‖p n x - g x‖ = ‖(∫ t in (-1 : ℝ)..1, g (x + t) * (q n t : ℂ)) - g x * ((∫ t in (-1 : ℝ)..1, q n t) : ℂ)‖
            have step_29 : ‖p n x - g x‖ = ‖∫ t in (-1 : ℝ)..1, (g (x + t) - g x) * (q n t : ℂ)‖
            have step_30 : ‖p n x - g x‖ ≤ ∫ t in (-1 : ℝ)..1, err t
            have step_31 : (∫ t in (-1 : ℝ)..1, err t) = (∫ t in (-1 : ℝ)..(-δ), err t) + (∫ t in (-δ)..δ, err t) + (∫ t in δ..1, err t)
            have step_32 : ∀ m k : ℕ, coefP m k = ∫ t in (0 : ℝ)..1, g t * Complex.ofReal ((coeff m k).eval t)
            have step_33 : (∫ t in (-1 : ℝ)..1, err t) ≤ 2 * M * (∫ t in (-1 : ℝ)..(-δ), q n t) + ε / 2 * (∫ t in (-δ)..δ, q n t) + 2 * M * (∫ t in δ..1, q n t)
            have step_34 : 2 * M * (∫ t in (-1 : ℝ)..(-δ), q n t) + ε / 2 * (∫ t in (-δ)..δ, q n t) + 2 * M * (∫ t in δ..1, q n t) ≤ 2 * M * n * (1 - δ ^ 2) ^ n * (1 - δ) + ε / 2 + 2 * M * n * (1 - δ ^ 2) ^ n * (1 - δ)
            have step_35 : 2 * M * n * (1 - δ ^ 2) ^ n * (1 - δ) + ε / 2 + 2 * M * n * (1 - δ ^ 2) ^ n * (1 - δ) < 4 * M * n * (1 - δ ^ 2) ^ n + ε / 2 ∧ 4 * M * n * (1 - δ ^ 2) ^ n + ε / 2 < ε
            conclude
          conclude
        conclude
      Hint "A convolution often inherits some property of the functions we are convolving."
      have step_36 : ∀ n : ℕ, (∃ Q : Polynomial ℝ, ∀ x : ℝ, q n x = Q.eval x) → ∃ P : Polynomial ℂ, ∀ x : ℝ, p n x = P.eval (x : ℂ)
      Hint "The same idea of the proof is often used to get other properties."
      have step_37 : ∀ n : ℕ, ((∀ k : ℕ, ContDiff ℝ k (q n)) ∨ (∀ k : ℕ, ContDiff ℝ k g)) → ∀ k : ℕ, ContDiff ℝ k (p n)
      have step_38 : ∀ (n d : ℕ) (b : Fin (d + 1) → ℝ → ℂ) (r : ℝ → ℂ), 0 < d → b (Fin.last d) ≠ 0 → (solvesODE d b r (fun x => (q n x : ℂ)) ∨ solvesODE d b r g) → solvesODE d b r (p n)
      conclude
    Hint "Etc."
    Hint "We have already seen that countable dense subsets can be very useful."
    claim separableIntervals : ∀ a b : ℝ, a ≤ b → hasCountableDense C(↥(Set.Icc a b), ℝ) ∧ hasCountableDense C(↥(Set.Icc a b), ℂ) :=
      intro a b hab
      have step_39 : hasCountableDense C(↥(Set.Icc a b), ℝ) → hasCountableDense C(↥(Set.Icc a b), ℂ)
      have step_40 : Dense (restrictedPolys a b)
      have step_41 : restrictedPolys a b ⊆ closure (ratPolys a b) → Dense (ratPolys a b)
      have step_42 : Countable ℚ ∧ Countable (Polynomial ℚ) ∧ (ratPolys a b).Countable
      have step_43 : hasCountableDense C(↥(Set.Icc (0 : ℝ) 1), ℝ) → hasCountableDense C(↥(Set.Icc a b), ℝ)
      claim unitInterval : restrictedPolys 0 1 ⊆ closure (ratPolys 0 1) :=
        claim approximateCoeffs : ∀ (n : ℕ) (a : ℕ → ℝ) (ε : ℝ), 0 < ε → ∃ b : ℕ → ℚ, ∀ x ∈ Icc (0 : ℝ) 1, |(∑ k ∈ Finset.range (n + 1), a k * x ^ k) - ∑ k ∈ Finset.range (n + 1), (b k : ℝ) * x ^ k| < ε :=
          intro n u ε hε
          let P : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (n + 1), u k * x ^ k
          choose ⟨v, hv⟩ : ∃ v : ℕ → ℚ, ∀ k ≤ n, |u k - (v k : ℝ)| < ε / ((n : ℝ) + 1)
          let Q : ℝ → ℝ := fun x => ∑ k ∈ Finset.range (n + 1), (v k : ℝ) * x ^ k
          have step_44 : ∀ x ∈ (Icc (0 : ℝ) 1), |P x - Q x| = |∑ k ∈ Finset.range (n + 1), (u k - (v k : ℝ)) * x ^ k| ∧ |∑ k ∈ Finset.range (n + 1), (u k - (v k : ℝ)) * x ^ k| ≤ (∑ k ∈ Finset.range (n + 1), |u k - (v k : ℝ)| * x ^ k) ∧ (∑ k ∈ Finset.range (n + 1), |u k - (v k : ℝ)| * x ^ k) ≤ (∑ k ∈ Finset.range (n + 1), |u k - (v k : ℝ)|) ∧ (∑ k ∈ Finset.range (n + 1), |u k - (v k : ℝ)|) < (∑ k ∈ Finset.range (n + 1), ε / ((n : ℝ) + 1)) ∧ (∑ k ∈ Finset.range (n + 1), ε / ((n : ℝ) + 1)) = ε
          conclude
        conclude
      conclude
    have step_45 : ∀ a b : ℝ, a ≤ b → Cardinal.mk C(↥(Set.Icc a b), ℂ) = Cardinal.mk ℝ
    have step_46 : ∀ a b : ℝ, a < b → Cardinal.mk ℝ < Cardinal.mk (↥(Set.Icc a b) → ℂ) ∧ Cardinal.mk (↥(Set.Icc a b) → ℂ) = Cardinal.mk (Set ℝ)
    have step_47 : ∀ a b : ℝ, a < b → Cardinal.mk C(↥(Set.Icc a b), ℂ) < Cardinal.mk (↥(Set.Icc a b) → ℂ)
    Hint "Warning!"
    have step_48 : ¬ (∀ f : ℝ → ℂ, ContinuousOn f (Icc (-1 : ℝ) 1) → complexApprox (-1) 1 f → ∃ c : ℕ → ℂ, ∀ x ∈ (Icc (-1 : ℝ) 1), HasSum (fun k : ℕ => c k * (x : ℂ) ^ k) (f x))
    have step_49 : ∀ f : ℝ → ℂ, AnalyticAt ℝ f 0 → ∀ k : ℕ, ContDiffAt ℝ k f 0
    have step_50 : Continuous (fun x : ℝ => |x|) ∧ realApprox (-1) 1 (fun x => |x|) ∧ ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0
    have step_51 : ¬ ∃ c : ℕ → ℝ, TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => ∑ k ∈ Finset.range (n + 1), c k * x ^ k) (fun x => |x|) atTop (Icc (-1 : ℝ) 1)
    have step_52 : ∃ P : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n x => (P n).eval x) (fun x => |x|) atTop (Icc (-1 : ℝ) 1) ∧ ∃ m n k : ℕ, k ≤ m ∧ k ≤ n ∧ (P m).coeff k ≠ (P n).coeff k
    claim absApprox : ∀ a : ℝ, 0 ≤ a → ∃ P : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n x => (P n).eval x) (fun x => |x|) atTop (Icc (-a) a) ∧ ∀ n : ℕ, (P n).eval 0 = 0 :=
      intro a ha
      have step_53 : ContinuousOn (fun x : ℝ => |x|) (Icc (-a) a)
      choose ⟨Q, hQ⟩ : ∃ Q : ℕ → Polynomial ℝ, TendstoUniformlyOn (fun n x => (Q n).eval x) (fun x => |x|) atTop (Icc (-a) a)
      let P : ℕ → Polynomial ℝ := fun n => Q n - Polynomial.C ((Q n).eval 0)
      have step_54 : ∀ n : ℕ, (P n).eval 0 = 0
      claim approx : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (-a) a, |(P n).eval x - abs x| < ε :=
        intro ε hε
        choose ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Icc (-a) a, |(Q n).eval x - abs x| < ε / 2
        have step_55 : ∀ n ≥ N, |(Q n).eval 0| < ε / 2
        have step_56 : ∀ n ≥ N, ∀ x ∈ Icc (-a) a, |(P n).eval x - abs x| = |(Q n).eval x - (Q n).eval 0 - abs x| ∧ |(Q n).eval x - (Q n).eval 0 - abs x| ≤ |(Q n).eval x - abs x| + |(Q n).eval 0| ∧ |(Q n).eval x - abs x| + |(Q n).eval 0| < ε / 2 + ε / 2 ∧ ε / 2 + ε / 2 = ε
        conclude
      conclude
    have step_57 : ∀ (a b : ℝ) (f : ℝ → ℂ), ContinuousOn f (Icc a b) → ∀ t ∈ Icc a b, ∃ P : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x : ℂ)) f atTop (Icc a b) ∧ ∀ n : ℕ, (P n).eval (t : ℂ) = f t
    have step_58 : ∀ (a b : ℝ) (f : ℝ → ℂ) (S : Finset ℝ), ContinuousOn f (Icc a b) → (S : Set ℝ) ⊆ Icc a b → ∃ P : ℕ → Polynomial ℂ, TendstoUniformlyOn (fun n (x : ℝ) => (P n).eval (x : ℂ)) f atTop (Icc a b) ∧ ∀ n : ℕ, ∀ t ∈ S, (P n).eval (t : ℂ) = f t
    Hint "11.7.2 Stone–Weierstrass approximation"
    have step_59 : ∀ a b : ℝ, a ≤ b → Dense (restrictedComplexPolys a b)
    Hint "What other kinds of families of functions are also dense?"
    Hint "And if the domain is an arbitrary metric space, then we no longer have polynomials to begin with."
    Hint "⁎ Named after the American mathematician Marshall Harvey Stone (1903–1989), and the German mathematician Karl Theodor Wilhelm Weierstrass (1815–1897)."
    let complexAlgebra : (Y : Type) → Set (Y → ℂ) → Prop := fun Y S => functionAlgebra ℂ S
    have step_60 : ∀ (Y : Type) (S : Set (Y → ℂ)), complexAlgebra Y S → ∀ f ∈ S, ∀ g ∈ S, f + g ∈ S
    have step_61 : ∀ (Y : Type) (S : Set (Y → ℂ)), complexAlgebra Y S → ∀ f ∈ S, ∀ g ∈ S, f * g ∈ S
    have step_62 : ∀ (Y : Type) (S : Set (Y → ℂ)), complexAlgebra Y S → ∀ c : ℂ, ∀ g ∈ S, c • g ∈ S
    let realAlgebra : (Y : Type) → Set (Y → ℝ) → Prop := fun Y S => functionAlgebra ℝ S
    have step_63 : ∀ f g : C(X, ℂ), IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x : X, dist (f x) (g x) ≤ c} (dist f g)
    have step_64 : ∀ f g : C(X, ℝ), IsLeast {c : ℝ | 0 ≤ c ∧ ∀ x : X, dist (f x) (g x) ≤ c} (dist f g)
    have step_65 : ∀ (S : Set C(X, ℂ)) (f : C(X, ℂ)), f ∈ closure S ↔ ∃ u : ℕ → C(X, ℂ), (∀ n, u n ∈ S) ∧ TendstoUniformly (fun n x => u n x) f atTop
    let complexClosure : Set C(X, ℂ) → Set C(X, ℂ) := fun S => closure S
    let realClosure : Set C(X, ℝ) → Set C(X, ℝ) := fun S => closure S
    have step_66 : ∀ a b : ℝ, a ≤ b → functionAlgebra ℂ (restrictedComplexPolys a b) ∧ closure (restrictedComplexPolys a b) = Set.univ
    have step_67 : ∀ a b : ℝ, a ≤ b → Dense (restrictedComplexPolys a b)
    have step_68 : ∀ S : Set C(X, ℂ), functionAlgebra ℂ S → functionAlgebra ℂ (complexClosure S)
    have step_69 : ∀ S : Set C(X, ℝ), functionAlgebra ℝ S → functionAlgebra ℝ (realClosure S)
    Hint "We distill the properties of polynomials that are sufficient for an approximation theorem."
    have step_70 : ∀ (Y : Type) (S : Set (Y → ℂ)), separatesOn S ↔ ∀ x y : Y, x ≠ y → ∃ f ∈ S, f x ≠ f y
    have step_71 : ∀ (Y : Type) (S : Set (Y → ℂ)), neverZeroTogether S ↔ ∀ x : Y, ∃ f ∈ S, f x ≠ 0
    let polysOn : (K : Type) → [Field K] → (S : Set K) → Set (↥S → K) := fun K inst S => {f | ∃ p : Polynomial K, ∀ x : ↥S, f x = p.eval x.val}
    claim polynomialExample : ∀ (K : Type) [Field K] (S : Set K), separatesOn (polysOn K S) ∧ neverZeroTogether (polysOn K S) :=
      intro K instK S
      have step_72 : (fun _ : ↥S => (1 : K)) ∈ polysOn K S ∧ neverZeroTogether (polysOn K S)
      have step_73 : (fun x : ↥S => x.val) ∈ polysOn K S ∧ ∀ x y : ↥S, x ≠ y → x.val ≠ y.val
      have step_74 : separatesOn (polysOn K S)
      conclude
    have step_75 : ∀ (m n : ℕ) (t : ℝ), Real.cos (m * t) * Real.cos (n * t) = Real.cos (((n : ℝ) + m) * t) / 2 + Real.cos (((n : ℝ) - m) * t) / 2
    have step_76 : functionAlgebra ℝ cosineFamily
    have step_77 : (∃ c : ℝ, c ≠ 0 ∧ (fun _ : ℝ => c) ∈ cosineFamily) ∧ neverZeroTogether cosineFamily
    have step_78 : ∀ f ∈ cosineFamily, ∀ t : ℝ, f (-t) = f t
    have step_79 : ∀ a : ℝ, 0 < a → ∃ x ∈ Icc (-a) a, ∃ y ∈ Icc (-a) a, x ≠ y ∧ ∀ f ∈ cosineFamily, f x = f y
    have step_80 : Real.cos ∈ cosineFamily ∧ Set.InjOn Real.cos (Icc 0 Real.pi)
    have step_81 : ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi, x ≠ y → ∃ f ∈ cosineFamily, f x ≠ f y
    let vanishing : Set C(↥(Set.Icc (0 : ℝ) 1), ℝ) := {f | ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ x : ↥(Set.Icc (0 : ℝ) 1), f x = p.eval x.val}
    have step_82 : functionAlgebra ℝ vanishing ∧ ∀ f ∈ vanishing, ∀ x : ↥(Set.Icc (0 : ℝ) 1), x.val = 0 → f x = 0
    have step_83 : (∀ f ∈ closure vanishing, ∀ x : ↥(Set.Icc (0 : ℝ) 1), x.val = 0 → f x = 0) ∧ closure vanishing ≠ Set.univ
    let constants : Set C(↥(Set.Icc (0 : ℝ) 1), ℝ) := {f | ∃ c : ℝ, ∀ x, f x = c}
    have step_84 : functionAlgebra ℝ constants ∧ ∃ x y : ↥(Set.Icc (0 : ℝ) 1), x ≠ y ∧ ∀ f ∈ constants, f x = f y
    have step_85 : closure constants = constants ∧ closure constants ≠ Set.univ
    have step_86 : ∀ (K Y : Type) [Field K] (S : Set (Y → K)), functionAlgebra K S → separatesOn S → neverZeroTogether S → ∀ (t : Finset Y) (v : Y → K), t.Nonempty → ∃ f ∈ S, ∀ x ∈ t, f x = v x
    claim interpolate : ∀ (K Y : Type) [Field K] (S : Set (Y → K)), functionAlgebra K S → separatesOn S → neverZeroTogether S → ∀ x y : Y, x ≠ y → ∀ c d : K, ∃ f ∈ S, f x = c ∧ f y = d :=
      intro K Y instK S hS hsep hnz x y hxy c d
      choose ⟨g, hg⟩ : ∃ g ∈ S, g x ≠ g y
      choose ⟨h, hh⟩ : ∃ h ∈ S, h x ≠ 0
      choose ⟨k, hk⟩ : ∃ k ∈ S, k y ≠ 0
      let f : Y → K := fun t => c * ((g t - g y) * h t) / ((g x - g y) * h x) + d * ((g t - g x) * k t) / ((g y - g x) * k y)
      have step_87 : ∀ t : Y, f t = c * (g t * h t - g y * h t) / (g x * h x - g y * h x) + d * (g t * k t - g x * k t) / (g y * k y - g x * k y)
      have step_88 : (g x - g y) * h x ≠ 0 ∧ (g y - g x) * k y ≠ 0
      have step_89 : f x = c ∧ f y = d
      have step_90 : f ∈ S
      conclude
    intro hA hsep hnonzero
    Hint "The proof is divided into several claims."
    claim absClosed : ∀ f ∈ closure A, |f| ∈ closure A :=
      intro f hf
      choose ⟨M, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : X, |f x| ≤ M
      claim approxAbs : ∀ ε : ℝ, 0 < ε → ∃ g ∈ closure A, ∀ x : X, |abs (f x) - g x| < ε :=
        intro ε hε
        choose ⟨n, c, hc⟩ : ∃ (n : ℕ) (c : ℕ → ℝ), 0 < n ∧ (∑ k ∈ Finset.Icc 1 n, c k * (0 : ℝ) ^ k) = 0 ∧ ∀ y ∈ Icc (-M) M, |abs y - (∑ k ∈ Finset.Icc 1 n, c k * y ^ k)| < ε
        have step_91 : functionAlgebra ℝ (closure A) ∧ (∑ k ∈ Finset.Icc 1 n, c k • f ^ k) ∈ closure A
        have step_92 : ∀ x : X, |f x| ≤ M ∧ |abs (f x) - (∑ k ∈ Finset.Icc 1 n, c k * (f x) ^ k)| < ε
        conclude
      have step_93 : |f| ∈ closure (closure A) ∧ IsClosed (closure A)
      have step_94 : |f| ∈ closure A
      conclude
    claim lattice : ∀ f ∈ closure A, ∀ g ∈ closure A, (f ⊔ g) ∈ closure A ∧ (f ⊓ g) ∈ closure A :=
      intro f hf g hg
      have step_95 : ∀ x : X, (f ⊔ g) x = max (f x) (g x) ∧ (f ⊓ g) x = min (f x) (g x)
      have step_96 : f ⊔ g = ((1 : ℝ) / 2) • (f + g) + ((1 : ℝ) / 2) • |f - g| ∧ f ⊓ g = ((1 : ℝ) / 2) • (f + g) - ((1 : ℝ) / 2) • |f - g|
      have step_97 : functionAlgebra ℝ (closure A) ∧ (f ⊔ g) ∈ closure A ∧ (f ⊓ g) ∈ closure A
      conclude
    have step_98 : ∀ (Y : Type) (s : Finset Y) (hs : s.Nonempty) (u : Y → C(X, ℝ)), (∀ y ∈ s, u y ∈ closure A) → s.sup' hs u ∈ closure A ∧ s.inf' hs u ∈ closure A
    claim lowerAt : ∀ (f : C(X, ℝ)) (x : X) (ε : ℝ), 0 < ε → ∃ g ∈ closure A, g x = f x ∧ ∀ t : X, g t > f t - ε :=
      intro f x ε hε
      choose ⟨u, hu⟩ : ∃ u : X → C(X, ℝ), ∀ y : X, u y ∈ A ∧ u y x = f x ∧ u y y = f y
      let U : X → Set X := fun y => {t | u y t > f t - ε}
      have step_99 : ∀ y : X, Continuous (fun t => u y t - f t) ∧ U y = (fun t => u y t - f t) ⁻¹' Ioi (-ε) ∧ IsOpen (U y)
      have step_100 : ∀ y : X, y ∈ U y
      have step_101 : (⋃ y : X, U y) = Set.univ
      choose ⟨s, hs⟩ : ∃ s : Finset X, s.Nonempty ∧ (⋃ y ∈ s, U y) = Set.univ
      let g : C(X, ℝ) := s.sup' hs.1 u
      have step_102 : g ∈ closure A
      Hint "See Figure 11.10."
      have step_103 : ∀ t : X, (∃ y ∈ s, t ∈ U y ∧ u y t > f t - ε) ∧ g t > f t - ε
      have step_104 : (∀ y : X, u y x = f x) ∧ g x = f x
      conclude
    have step_105 : ∀ (f : C(X, ℝ)) (x : X) (ε : ℝ), 0 < ε → ∃ g ∈ closure A, g x = f x ∧ (∀ t : X, f t - ε < g t) ∧ ∃ S : Set X, IsOpen S ∧ x ∈ S ∧ ∀ t ∈ S, |g t - f t| < ε
    Hint "Figure 11.10: Construction of $g_x$ out of two $h_{y_1}$ (longer dashes) and $h_{y_2}$ (shorter dashes)."
    claim bothSides : ∀ (f : C(X, ℝ)) (ε : ℝ), 0 < ε → ∃ φ ∈ closure A, ∀ t : X, |f t - φ t| < ε :=
      intro f ε hε
      claim nonemptyCover : Nonempty X → ∃ φ ∈ closure A, ∀ t : X, |f t - φ t| < ε :=
        intro hX
        choose ⟨g, hg⟩ : ∃ g : X → C(X, ℝ), ∀ x : X, g x ∈ closure A ∧ g x x = f x ∧ ∀ t : X, g x t > f t - ε
        let V : X → Set X := fun x => {t | g x t < f t + ε}
        have step_106 : ∀ x : X, IsOpen (V x)
        have step_107 : ∀ x : X, g x x = f x ∧ x ∈ V x
        have step_108 : (⋃ x : X, V x) = Set.univ
        choose ⟨s, hs⟩ : ∃ s : Finset X, s.Nonempty ∧ (⋃ x ∈ s, V x) = Set.univ
        let φ : C(X, ℝ) := s.inf' hs.1 g
        have step_109 : φ ∈ closure A
        have step_110 : ∀ t : X, φ t < f t + ε
        have step_111 : ∀ t : X, (∀ x : X, g x t > f t - ε) ∧ φ t > f t - ε
        have step_112 : ∀ t : X, -ε < φ t - f t ∧ φ t - f t < ε
        conclude
      conclude
    have step_113 : (∀ (f : C(X, ℝ)) (ε : ℝ), 0 < ε → ∃ φ ∈ closure A, ∀ t : X, |f t - φ t| < ε) → closure A = Set.univ
    have step_114 : (∀ f : C(X, ℝ), f ∈ closure (closure A)) ∧ IsClosed (closure A) ∧ closure (closure A) = closure A
    conclude
