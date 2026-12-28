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
open scoped BigOperators Classical
def uLog (x : ℝ) : ℝ := Real.log x / Real.log 2
def uTerm (x : ℝ) : ℝ := -x * uLog x
def uBinary (x : ℝ) : ℝ := uTerm x + uTerm (1-x)
def uOr (x y : ℝ) : ℝ := x + y - x*y
def uGain (x y : ℝ) : ℝ := uBinary (uOr x y) - uBinary x
def uSym (x y : ℝ) : ℝ := uBinary (uOr x y) - (uBinary x + uBinary y)/2
def uQuot (x y : ℝ) : ℝ := 2*uBinary (uOr x y)/(uBinary x + uBinary y)
def uLower (s : ℝ) : ℝ := uBinary (0.9*s)/uBinary (0.5*s)
def uUnit (p : ℝ) : Prop := p ∈ Set.Icc (0:ℝ) 1
def uSmall (p : ℝ) : Prop := p ∈ Set.Icc (0:ℝ) 0.1
def uProb {Ω : Type} [Fintype Ω] (q : Ω → ℝ) : Prop := (∀ c, 0 ≤ q c) ∧ (∑ c, q c) = 1
def uPr {Ω : Type} [Fintype Ω] (q : Ω → ℝ) (E : Set Ω) : ℝ := ∑ c, if c ∈ E then q c else 0
def uPush {Ω : Type} [Fintype Ω] {S : Type} (q : Ω → ℝ) (X : Ω → S) (x : S) : ℝ := uPr q {c | X c = x}
def uEnt {Ω : Type} [Fintype Ω] {S : Type} [Fintype S] (q : Ω → ℝ) (X : Ω → S) : ℝ := ∑ x : S, uTerm (uPush q X x)
def uCond {Ω : Type} [Fintype Ω] {S : Type} [Fintype S] {T : Type} [Fintype T] (q : Ω → ℝ) (X : Ω → S) (Y : Ω → T) : ℝ := uEnt q (fun c => (X c,Y c)) - uEnt q Y
def uMut {Ω : Type} [Fintype Ω] {S : Type} [Fintype S] {T : Type} [Fintype T] (q : Ω → ℝ) (X : Ω → S) (Y : Ω → T) : ℝ := uEnt q X - uCond q X Y
def uPair {S : Type} (q : S → ℝ) (z : S × S) : ℝ := q z.1 * q z.2
def uMean {S : Type} [Fintype S] (q p : S → ℝ) : ℝ := ∑ c, q c * p c
def uSingle {S : Type} [Fintype S] (q p : S → ℝ) : ℝ := ∑ c, q c * uBinary (p c)
def uBoth {S : Type} [Fintype S] (q r p : S → ℝ) : ℝ := ∑ c, ∑ d, q c * r d * uBinary (uOr (p c) (p d))
def uRestrict {S : Type} [Fintype S] (q : S → ℝ) (E : Set S) (c : S) : ℝ := if c ∈ E then q c / uPr q E else 0
def uBitLaw {S : Type} (q p : S → ℝ) (z : S × Fin 2) : ℝ := q z.1 * (if z.2 = 1 then p z.1 else 1-p z.1)
def uHist {n : ℕ} (i : Fin n) (x : Fin n → Fin 2) : Fin n → Fin 2 := fun j => if j < i then x j else 0
def uMerge {n : ℕ} (z : (Fin n → Fin 2) × (Fin n → Fin 2)) : Fin n → Fin 2 := fun i => max (z.1 i) (z.2 i)
def uStep {Ω : Type} [Fintype Ω] {n : ℕ} (q : Ω → ℝ) (X : Ω → Fin n → Fin 2) (i : Fin n) : ℝ := uCond q (fun c => X c i) (fun c => uHist i (X c))
def uKernel {n : ℕ} (w : (Fin n → Fin 2) → ℝ) (i : Fin n) (c : Fin n → Fin 2) : ℝ := uPr w {x | uHist i x = c ∧ x i = 1} / uPush w (uHist i) c
def uParity (x : Fin 4) : Fin 2 := Fin.ofNat 2 (x.val % 2)
def uCounter (z : Fin 4 × Fin 4) : ℝ := if uParity z.1 = uParity z.2 then 1/8 else 0
def uParityPair (z : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) : Fin 2 × Fin 2 := (uParity z.1.2,uParity z.2.2)
def uRare (t : ℝ) (i : Fin 2) : ℝ := if i = 1 then t else 1-t
def uRareBit (i : Fin 2) : ℝ := if i = 1 then 1/2 else 0
def uTech : Prop := ∀ (k : ℕ) (q p : Fin k → ℝ), uProb q → (∀ c, uUnit (p c)) → uMean q p ≤ 0.01 → 1.26 * uSingle q p ≤ uBoth q q p
#record reading (n : ℕ) (w : (Fin n → Fin 2) → ℝ) (hw : uProb w) (hmarg : ∀ i : Fin n, uPr w {x | x i = 1} ≤ 0.01) : 1.26 * uEnt w id ≤ uEnt (uPair w) uMerge := by
  declarative
    let logTwo : ℝ → ℝ := fun x => Real.log x / Real.log 2
    let bitUnion : Fin 2 → Fin 2 → Fin 2 := fun x y => max x y
    Hint "We quickly review two properties of conditional entropy that we require to complete the proofs."
    Hint "We refer the reader to Cover and Thomas [6] for additional background on information theory."
    let prefixOf : (i : Fin n) → (Fin n → Fin 2) → (Fin n → Fin 2) := fun i x j => if j < i then x j else 0
    have step_1 : ∀ (Ω : Type) [Fintype Ω] (q : Ω → ℝ) (X : Ω → Fin n → Fin 2), uProb q → uEnt q X = ∑ i, uStep q X i
    claim conditioning : ∀ (k s t r : ℕ) (q : Fin k → ℝ) (X : Fin k → Fin s) (Y : Fin k → Fin t) (f : Fin t → Fin r), uProb q → uCond q X Y ≤ uCond q X (f ∘ Y) :=
      Hint "We quickly prove property (2)."
      intro k s t r q X Y f hq
      have step_2 : ∀ y : Fin t, ∀ z : Fin r, uPr q {a | Y a = y ∧ f (Y a) = z} = if f y = z then uPush q Y y else 0
      have step_3 : ∀ (x : Fin s) (y : Fin t) (z : Fin r), uPr q {a | X a = x ∧ Y a = y ∧ f (Y a) = z} * uPush q Y y = uPr q {a | X a = x ∧ Y a = y} * uPr q {a | Y a = y ∧ f (Y a) = z}
      have step_4 : uMut q X (f ∘ Y) ≤ uMut q X Y
      have step_5 : uEnt q X - uCond q X (f ∘ Y) ≤ uEnt q X - uCond q X Y
      conclude
    Hint "In this section we prove our main result."
    let A : (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 2) := Prod.fst
    let B : (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 2) := Prod.snd
    let U : (Fin n → Fin 2) × (Fin n → Fin 2) → (Fin n → Fin 2) := uMerge
    let law : (Fin n → Fin 2) × (Fin n → Fin 2) → ℝ := uPair w
    let bitwise : Prop := ∀ i : Fin n, 1.26 * uStep law A i ≤ uStep law U i
    have step_6 : ∀ z i, U z i = bitUnion (A z i) (B z i)
    have step_7 : bitwise → 1.26 * uEnt law A ≤ uEnt law U
    have step_8 : uTech → bitwise
    claim bernoulliBound : ∀ (k : ℕ) (q p : Fin k → ℝ), uProb q → (∀ c, uUnit (p c)) → uMean q p ≤ 0.01 → 1.26 * uCond (uBitLaw q p) Prod.snd Prod.fst ≤ uCond (uPair (uBitLaw q p)) (fun z => max z.1.2 z.2.2) (fun z => (z.1.1,z.2.1)) :=
      intro k q p hq
      intro hp
      have step_9 : uProb (uBitLaw q p) ∧ ∀ c, uPush (uBitLaw q p) Prod.fst c = q c ∧ uBitLaw q p (c,1) = q c * p c
      have step_10 : uCond (uBitLaw q p) Prod.snd Prod.fst = uSingle q p
      have step_11 : ∀ c : Fin k, uEnt (uRare (p c)) id = uBinary (p c)
      intro hmean
      have step_12 : uProb (uPair (uBitLaw q p)) ∧ ∀ a b, uPair (uBitLaw q p) (a,b) = uBitLaw q p a * uBitLaw q p b
      have step_13 : 1.26 * uCond (uBitLaw q p) Prod.snd Prod.fst ≤ uCond (uPair (uBitLaw q p)) (fun z => max z.1.2 z.2.2) (fun z => (z.1.1,z.2.1))
      conclude
    have step_14 : ∀ (k : ℕ) (q p : Fin k → ℝ), uProb q → (∀ c, uUnit (p c)) → (uCond (uPair (uBitLaw q p)) (fun z => max z.1.2 z.2.2) (fun z => (z.1.1,z.2.1)) = uBoth q q p ∧ uCond (uBitLaw q p) Prod.snd Prod.fst = uSingle q p)
    have step_15 : uTech
    have step_16 : ∀ x y : ℝ, uUnit x → uUnit y → uOr x y = 1 - (1-x)*(1-y)
    have step_17 : ∀ i, uPush law (fun z => (uHist i (A z), A z i)) = uBitLaw (uPush w (uHist i)) (uKernel w i) ∧ uPush law (fun z => (uHist i (B z), B z i)) = uBitLaw (uPush w (uHist i)) (uKernel w i)
    Hint "The constant $0.01$ was not optimized as new ideas will be needed to achieve a tight result."
    have step_18 : ∀ t : ℝ, 0 ≤ t → t < (3-Real.sqrt 5)/2 → ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (q p : Fin k → ℝ), uProb q → (∀ c, uUnit (p c)) → uMean q p = t → (1+ε)*uSingle q p ≤ uBoth q q p
    Hint "We discuss challenges in obtaining a stronger bound for Lemma 1 along with counter examples to natural strengthenings in Section 4."
    have step_19 : uTech → 1.26 * uEnt law A ≤ uEnt law U
    claim perCoordinate : ∀ i : Fin n, 1.26 * uStep law A i ≤ uStep law U i :=
      intro i
      have step_20 : uCond law (fun z => U z i) (fun z => (uHist i (A z), uHist i (B z))) ≤ uStep law U i
      Hint "We pause here to remark that (2) is the crucial step which takes advantage of the power of the information theoretic formulation."
      have step_21 : ∀ z, uHist i (U z) = uMerge (uHist i (A z), uHist i (B z))
      have step_22 : uCond law (fun z => U z i) (fun z => (uHist i (A z), uHist i (B z))) ≤ uCond law (fun z => U z i) (fun z => uHist i (U z))
      let histLaw : (Fin n → Fin 2) → ℝ := uPush w (uHist i)
      have step_23 : uPush law (fun z => (uHist i (A z), uHist i (B z))) = uPair histLaw
      let pBit : (Fin n → Fin 2) → ℝ := uKernel w i
      have step_24 : (∀ c, uUnit (pBit c)) ∧ uStep law A i = uSingle histLaw pBit ∧ uCond law (fun z => U z i) (fun z => (uHist i (A z), uHist i (B z))) = uBoth histLaw histLaw pBit
      have step_25 : uMean histLaw pBit = uPr w {x | x i = 1} ∧ uMean histLaw pBit ≤ 0.01
      have step_26 : 1.26 * uStep law A i ≤ uCond law (fun z => U z i) (fun z => (uHist i (A z), uHist i (B z)))
      conclude
    have step_27 : 1.26 * uEnt law A ≤ uEnt law U
    have step_28 : uEnt law A = uEnt w id
    have step_29 : uEnt law U = ∑ i, uStep law U i
    have step_30 : uEnt law A = ∑ i, uStep law A i
    Hint "For this section, we can forget all of the structure contained in the random variables $A_{<i}$ and $B_{<i}$."
    claim technical : ∀ (k : ℕ) (q p : Fin k → ℝ), uProb q → (∀ c, uUnit (p c)) → uMean q p ≤ 0.01 → 1.26 * uSingle q p ≤ uBoth q q p :=
      intro k q p hq hp
      intro hmean
      let μ : ℝ := 0.01
      let gain : ℝ → ℝ → ℝ := fun x y => uBinary (uOr x y) - uBinary x
      have step_31 : ∃ x : ℝ, uUnit x ∧ ¬ ConvexOn ℝ (Set.Icc (0:ℝ) 1) (gain x)
      have step_32 : ∃ q₀ p₀ : Fin 2 → ℝ, uProb q₀ ∧ (∀ c, uUnit (p₀ c)) ∧ uMean q₀ p₀ = μ ∧ uBoth q₀ q₀ p₀ - uSingle q₀ p₀ < uBinary (2*μ-μ^2) - uBinary μ
      have step_33 : ∀ p₀ : Fin k → ℝ, (∀ c, p₀ c = 0 ∨ p₀ c = 1) → uSingle q p₀ = 0 ∧ uBoth q q p₀ = 0
      have step_34 : ∀ (m : ℕ) (v : Fin m → ℝ) (Z : Fin m → Fin 2) (d : Fin 2 → Fin 2), uProb v → uCond v (d ∘ Z) Z = 0
      have step_35 : ¬ ConvexOn ℝ (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1) (fun z : ℝ × ℝ => uSym z.1 z.2)
      Hint "Another natural approach is to look for a purely information theoretic proof of Lemma 1."
      let stronger : Prop := ∀ (m r : ℕ) (w₀ : Fin m × Fin m → ℝ) (φ : Fin m → Fin m → Fin r), uProb w₀ → uEnt w₀ Prod.snd ≤ uEnt (uPair w₀) (fun z => φ z.1.2 z.2.2) → uCond w₀ Prod.snd Prod.fst ≤ uCond (uPair w₀) (fun z => φ z.1.2 z.2.2) (fun z => (z.1.1,z.2.1))
      have step_36 : ¬ stronger
      have step_37 : uProb uCounter ∧ ∀ x : Fin 4, uPush uCounter Prod.fst x = 1/4 ∧ uPush uCounter Prod.snd x = 1/4
      have step_38 : ∀ c x : Fin 4, uCounter (c,x) / uPush uCounter Prod.fst c = if uParity x = uParity c then 1/2 else 0
      let parities : Fin 4 → Fin 4 → Fin 2 × Fin 2 := fun x y => (uParity x,uParity y)
      have step_39 : uEnt (uPair uCounter) uParityPair = uEnt uCounter Prod.snd ∧ uEnt uCounter Prod.snd = uLog 4
      have step_40 : uCond uCounter Prod.snd Prod.fst = 1 ∧ uCond (uPair uCounter) uParityPair (fun z => (z.1.1,z.2.1)) = 0
      have step_41 : ∀ z, 0 < uPair uCounter z → uParityPair z = parities z.1.1 z.2.1
      Hint "Thus any proof of Lemma 1 will need to make careful use of properties of the union function."
      Hint "Having been unable to make the above two proof strategies work, we resort to a more direct estimation of the terms in inequality (5)."
      Hint "Our argument is quite wasteful and surely is far from tight."
      Hint "First we provide a proof sketch."
      let C₀ : Set (Fin k) := {c | p c ≤ 0.1}
      let C₁ : Set (Fin k) := C₀ᶜ
      let w₀ : ℝ := uPr q C₀
      let w₁ : ℝ := uPr q C₁
      have step_42 : w₁ = uPr q {c | 0.1 < p c} ∧ w₁ ≤ uMean q p / 0.1 ∧ uMean q p / 0.1 ≤ 0.1
      have step_43 : 0.1 * uPr q {c | 0.1 < p c} ≤ uMean q p
      have step_44 : 0.9 ≤ w₀ ∧ w₀ + w₁ = 1
      let lowLeft : Set (Fin k × Fin k) := {z | z.1 ∈ C₀}
      let lowRight : Set (Fin k × Fin k) := {z | z.2 ∈ C₀}
      let low : Fin k → ℝ := uRestrict q C₀
      let high : Fin k → ℝ := uRestrict q C₁
      have step_45 : uSingle q p = w₀ * uSingle low p + w₁ * uSingle high p
      have step_46 : ∀ c ∈ C₀, ∀ d ∈ C₀, 1.4 * ((uBinary (p c) + uBinary (p d))/2) ≤ uBinary (uOr (p c) (p d))
      have step_47 : 1.26 * w₀ * uSingle low p ≤ w₀^2 * uBoth low low p
      have step_48 : ∀ c ∈ C₀, ∀ d ∈ C₁, 0.9*uBinary (p d) ≤ uBinary (uOr (p c) (p d))
      have step_49 : 1.62 * w₁ * uSingle high p ≤ 2*w₀*w₁*uBoth low high p
      Hint "Example 3 discussed in the introduction helped to motivate the decomposition considered in equations (7) and (8)."
      have step_50 : ∀ t : ℝ, 0 < t → t ≤ μ → uSingle (uRare t) uRareBit = t*uBinary (uRareBit 1) ∧ uBinary (uRareBit 0) = 0
      have step_51 : ∀ t : ℝ, 0 < t → t ≤ μ → uSingle (uRare t) uRareBit ≤ 2*(1-t)*t*uBinary (uOr (uRareBit 0) (uRareBit 1))
      have step_52 : Tendsto (fun t : ℝ => t^2*(2*uBinary (uRareBit 1))/(t*uBinary (uRareBit 1))) (𝓝[>] 0) (𝓝 0)
      have step_53 : 0 ≤ w₁^2 * uBoth high high p ∧ uSingle q p ≤ w₀^2*uBoth low low p + 2*w₀*w₁*uBoth low high p
      Hint "However, a tight version of Lemma 1 will require a more careful analysis."
      Hint "We now make the above proof sketch rigorous with the following sequence of lemmas."
      claim smallPair : ∀ x y : ℝ, uSmall x → uSmall y → 1.4*((uBinary x + uBinary y)/2) ≤ uBinary (uOr x y) :=
        intro x y hx hy
        let wanted : Prop := 1.4*((uBinary x + uBinary y)/2) ≤ uBinary (uOr x y)
        have step_54 : x = 0 → y = 0 → wanted
        let D : Set (ℝ × ℝ) := {z | uSmall z.1 ∧ uSmall z.2 ∧ z ≠ (0,0)}
        have step_55 : ∀ z ∈ D, uQuot z.1 z.2 = 2*uBinary (uOr z.1 z.2)/(uBinary z.1 + uBinary z.2)
        have step_56 : (uBinary x + uBinary y)/2 ≤ uBinary ((x+y)/2)
        have step_57 : 0.9*(x+y) ≤ uOr x y
        have step_58 : (x,y) ∈ D → uLower (x+y) ≤ uQuot x y
        have step_59 : MonotoneOn uBinary (Set.Icc (0:ℝ) (1/2)) ∧ uOr x y ≤ 1/2 ∧ 0.9*(x+y) ≤ 1/2
        have step_60 : ∀ s ∈ Set.Ioc (0:ℝ) 0.2, uLower 0.2 ≤ uLower s
        have step_61 : AntitoneOn uLower (Set.Ioc (0:ℝ) 0.2)
        have step_62 : (x,y) ∈ D → uLower 0.2 < uQuot x y
        have step_63 : uLower 0.2 = 1.45
        conclude
      have step_64 : |uLower 0.2 - 1.450071| < 0.000001
      claim mixedPair : ∀ x y : ℝ, uUnit x → uUnit y → (1-x)*uBinary y ≤ uBinary (uOr x y) :=
        intro x y hx hy
        have step_65 : x*uBinary 1 + (1-x)*uBinary y ≤ uBinary (x*1+(1-x)*y)
        have step_66 : x*uBinary 1 + (1-x)*uBinary y = (1-x)*uBinary y
        conclude
      have step_67 : ∀ c, q c = uPush q id c
      let q₀ : Fin k → ℝ := uRestrict q C₀
      have step_68 : ∀ c ∈ C₀, q₀ c = q c/w₀
      claim lowEstimate : 1.26 * w₀ * uSingle low p ≤ w₀^2 * uBoth low low p :=
        have step_69 : ∀ x y : ℝ, uSmall x → uSmall y → (x,y) ≠ (0,0) → uQuot 0.1 0.1 ≤ uQuot x y
        have step_70 : |uQuot 0.1 0.1 - 1.496| ≤ 0.0005
        have step_71 : w₀*uSingle low p = w₀*uSingle q₀ p
        have step_72 : w₀*uSingle low p = w₀/2 * (∑ c, low c * (uBinary (p c)+uSingle low p))
        have step_73 : w₀*uSingle low p = w₀*(∑ c, ∑ d, low c * low d * ((uBinary (p c)+uBinary (p d))/2))
        have step_74 : w₀*(∑ c, ∑ d, low c * low d * ((uBinary (p c)+uBinary (p d))/2)) ≤ w₀/1.4*uBoth low low p
        have step_75 : w₀/1.4*uBoth low low p ≤ w₀^2/1.26*uBoth low low p
        have step_76 : 1.26 * (w₀*uSingle low p) ≤ w₀^2*uBoth low low p
        conclude
      have step_77 : (1.4:ℝ)*0.9 = 1.26
      claim mixedEstimate : 1.62 * w₁ * uSingle high p ≤ 2*w₀*w₁*uBoth low high p :=
        have step_78 : 2*w₀*w₁*uBoth low high p = 2*(∑ c ∈ C₀.toFinset, ∑ d ∈ C₁.toFinset, q c*q d*uBinary (uOr (p c) (p d)))
        have step_79 : 2*(∑ c ∈ C₀.toFinset, ∑ d ∈ C₁.toFinset, q c*q d*(1-p c)*uBinary (p d)) ≤ 2*(∑ c ∈ C₀.toFinset, ∑ d ∈ C₁.toFinset, q c*q d*uBinary (uOr (p c) (p d)))
        have step_80 : 2*(∑ c ∈ C₀.toFinset, ∑ d ∈ C₁.toFinset, q c*q d*(1-p c)*uBinary (p d)) = 2*(∑ c ∈ C₀.toFinset, q c*(1-p c))*(∑ d ∈ C₁.toFinset, q d*uBinary (p d))
        have step_81 : 2*(∑ c ∈ C₀.toFinset, q c*(1-p c))*(∑ d ∈ C₁.toFinset, q d*uBinary (p d)) = 2*w₁*uSingle high p*(∑ c ∈ C₀.toFinset, q c*(1-p c))
        have step_82 : 2*w₁*uSingle high p*(∑ c ∈ C₀.toFinset, q c*0.9) ≤ 2*w₁*uSingle high p*(∑ c ∈ C₀.toFinset, q c*(1-p c))
        have step_83 : 2*w₁*uSingle high p*(∑ c ∈ C₀.toFinset, q c*0.9) = 1.8*w₀*w₁*uSingle high p
        have step_84 : 1.62*w₁*uSingle high p ≤ 1.8*w₀*w₁*uSingle high p
        conclude
      Hint "We can now quickly finish the proof of Lemma 1."
      have step_85 : uBoth q q p = w₀^2*uBoth low low p + 2*w₀*w₁*uBoth low high p + w₁^2*uBoth high high p
      have step_86 : uPr (uPair q) (lowLeft ∩ lowRight) = w₀^2
      have step_87 : uPr (uPair q) ((lowLeft ∩ lowRightᶜ) ∪ (lowLeftᶜ ∩ lowRight)) = 2*w₀*w₁
      have step_88 : uBoth low high p = uBoth high low p
      have step_89 : uPr (uPair q) (lowLeftᶜ ∩ lowRightᶜ) = w₁^2
      have step_90 : 1.26 * w₀ * uSingle low p ≤ w₀^2 * uBoth low low p
      have step_91 : 1.62 * w₁ * uSingle high p ≤ 2*w₀*w₁*uBoth low high p
      have step_92 : 0 ≤ w₁*uSingle high p ∧ 1.26*w₁*uSingle high p ≤ 1.62*w₁*uSingle high p
      have step_93 : 0 ≤ w₁^2*uBoth high high p
      have step_94 : 1.26 * uSingle q p ≤ uBoth q q p
      conclude
    conclude
