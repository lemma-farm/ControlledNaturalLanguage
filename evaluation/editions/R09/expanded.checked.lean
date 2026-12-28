import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open scoped BigOperators Classical
structure SpreadData where
  n : ℕ
  k : ℕ
  ell : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  x : ℕ
  β : ℝ
  γ : ℝ
  ε : ℝ
  κ : ℝ
  ρ : ℝ
  r : ℝ
  S : ℕ → Finset ℕ
  U : Finset ℕ
  V : Finset ℕ
def bitsLog (z : ℝ) : ℝ := Real.log z / Real.log 2
def meanF {α : Type} (s : Finset α) (f : α → ℝ) : ℝ := (∑ i ∈ s, f i) / s.card
def rateF {α : Type} (s : Finset α) (p : α → Prop) : ℝ := meanF s (fun i => if p i then 1 else 0)
def leastCost (I : Finset ℕ) (f : ℕ → ℕ) : ℕ := if h : ∃ i ∈ I, ∀ j ∈ I, f i ≤ f j then Nat.find h else 0
def universeF (q : SpreadData) : Finset ℕ := Finset.range q.n
def indicesF (q : SpreadData) : Finset ℕ := Finset.range q.ell
def eligibleF (q : SpreadData) (x : ℕ) (W : Finset ℕ) : Finset ℕ := (indicesF q).filter (fun y => q.S y ⊆ q.S x ∪ W)
def winnerF (q : SpreadData) (x : ℕ) (W : Finset ℕ) : ℕ := leastCost (eligibleF q x W) (fun y => (q.S y \ W).card)
def chiF (q : SpreadData) (x : ℕ) (W : Finset ℕ) : Finset ℕ := q.S (winnerF q x W) \ W
def spreadF (q : SpreadData) : Prop := (∀ i ∈ indicesF q, q.S i ⊆ universeF q ∧ (q.S i).card = q.k) ∧ ∀ z : Finset ℕ, z.Nonempty → (((indicesF q).filter (fun i => z ⊆ q.S i)).card : ℝ) ≤ q.r ^ (q.k - z.card : ℤ)
def setupF (q : SpreadData) : Prop := 0 < q.k ∧ 0 < q.γ ∧ q.γ < 1/2 ∧ 0 < q.ε ∧ q.ε < 1/2 ∧ q.r = q.β * (1/q.γ) * bitsLog (q.k / q.ε) ∧ q.r ^ q.k ≤ q.ell ∧ spreadF q
def sizesF (q : SpreadData) (w : ℕ) : Finset (Finset ℕ) := (universeF q).powersetCard w
def expectedAt (q : SpreadData) (W : Finset ℕ) : ℝ := meanF (indicesF q) (fun x => (chiF q x W).card)
def expectedF (q : SpreadData) (w : ℕ) : ℝ := meanF (sizesF q w) (expectedAt q)
def hitF (q : SpreadData) (w : ℕ) : ℝ := rateF (sizesF q w) (fun W => ∃ y ∈ indicesF q, q.S y ⊆ W)
def targetF (β : ℝ) : Prop := ∀ q : SpreadData, q.β = β → setupF q → ∀ w : ℕ, w ≤ q.n → q.γ*q.n ≤ w → expectedF q w < q.ε ∧ 1 - q.ε < hitF q w
def prefixF {α : Type} (I : Finset α) (E : α → List Bool) : Prop := ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ¬ ∃ s : List Bool, E j = E i ++ s
def canCode {α : Type} (I : Finset α) (b : ℝ) : Prop := ∃ E : α → List Bool, prefixF I E ∧ ∀ i ∈ I, ((E i).length : ℝ) ≤ b
def distF (t : ℕ) (p : ℕ → ℝ) : Prop := (∀ i < t, 0 < p i) ∧ (∑ i ∈ Finset.range t, p i) = 1
def entropyF (t : ℕ) (p : ℕ → ℝ) : ℝ := - ∑ i ∈ Finset.range t, p i * bitsLog (p i)
def kraftF (t : ℕ) (E : ℕ → List Bool) : ℝ := ∑ i ∈ Finset.range t, (2:ℝ) ^ (-(E i).length : ℤ)
def avgLengthF (t : ℕ) (E : ℕ → List Bool) : ℝ := meanF (Finset.range t) (fun i => (E i).length)
def wordF (N : ℕ) (s : Finset ℕ) : List Bool := (List.range N).map (fun i => decide (i ∈ s))
def prefixPrF (t N : ℕ) (E : ℕ → List Bool) : ℝ := rateF (Finset.range N).powerset (fun s => ∃ i < t, ∃ tail : List Bool, wordF N s = E i ++ tail)
def shortenedF (q : SpreadData) (f : ℕ → ℕ) : SpreadData := {q with ell := ⌈q.r^q.k⌉₊, S := q.S ∘ f}
def reductionF (q : SpreadData) (f : ℕ → ℕ) : Prop := Set.InjOn f (↑(Finset.range ⌈q.r^q.k⌉₊)) ∧ ∀ i < ⌈q.r^q.k⌉₊, f i < q.ell
def scaleF (q : SpreadData) (i : ℕ) : ℝ := q.κ * i * q.n / q.r
def decayF (q : SpreadData) (i w : ℕ) : Prop := expectedF q w ≤ q.k * (2/3:ℝ)^i
def indF (q : SpreadData) : Prop := setupF q ∧ q.ell = ⌈q.r^q.k⌉₊ ∧ (q.m:ℝ) ≤ q.r*q.γ/q.κ
def blockF (q : SpreadData) : Prop := indF q ∧ 0 < q.m ∧ q.u = ⌈scaleF q (q.m-1)⌉₊ ∧ scaleF q q.m ≤ q.u + (q.v:ℝ) ∧ q.u + q.v ≤ q.n
def availF (q : SpreadData) : Finset (Finset ℕ) := (universeF q \ q.U).powersetCard q.v
def pairF (q : SpreadData) : Finset (ℕ × Finset ℕ) := (indicesF q) ×ˢ (availF q)
def meanNext (q : SpreadData) : ℝ := meanF (availF q) (fun V => expectedAt q (q.U ∪ V))
def contractF (q : SpreadData) : Prop := meanNext q ≤ (2/3:ℝ)*expectedAt q q.U
def fixedF (q : SpreadData) : Prop := blockF q ∧ q.U ∈ sizesF q q.u ∧ 6 < q.r ∧ 2 < q.κ ∧ 1 < q.β ∧ q.κ/2 ≤ q.r*q.v/q.n ∧ (q.n:ℝ)/3 ≤ (q.n:ℝ)-q.u-q.k
def subF (q : SpreadData) (z : ℕ × Finset ℕ) : SpreadData := {q with x := z.1, V := z.2}
def activeF (q : SpreadData) : Prop := fixedF q ∧ ∀ x ∈ indicesF q, (chiF q x q.U).Nonempty
def pointF (q : SpreadData) : Prop := activeF q ∧ (q.x,q.V) ∈ pairF q
def leftF (q : SpreadData) : Finset ℕ := chiF q q.x q.U
def wholeF (q : SpreadData) : Finset ℕ := q.U ∪ q.V
def rightF (q : SpreadData) : Finset ℕ := chiF q q.x (wholeF q)
def overF (q : SpreadData) : Finset ℕ := wholeF q ∪ leftF q
def lF (q : SpreadData) : ℕ := (leftF q).card
def rF (q : SpreadData) : ℕ := (rightF q).card
def binF (q : SpreadData) : ℝ := Nat.choose (q.n-q.u) q.v
def baseF (q : SpreadData) : ℝ := bitsLog (q.r^q.k * binF q)
def budgetF (q : SpreadData) (a b : ℝ) : ℝ := baseF q + a*lF q - b*rF q
def savesF (q : SpreadData) (a b : ℝ) : Prop := ∃ E : ℕ × Finset ℕ → List Bool, prefixF (pairF q) E ∧ ∀ z ∈ pairF q, ((E z).length : ℝ) ≤ budgetF (subF q z) a b
def tauF (q : SpreadData) (A : Finset ℕ) : Finset ℕ := (indicesF q).filter (fun y => A ⊆ chiF q y q.U ∧ chiF q y q.U ⊆ q.V ∪ leftF q ∧ (chiF q y q.U).card = lF q)
def thresholdF (q : SpreadData) (h : ℕ) : ℝ := q.r^q.k * (q.ρ*q.v/q.n)^lF q * ((q.v:ℝ)*q.r/q.n)^(-(h:ℤ))
def phiF (q : SpreadData) : ℝ := thresholdF q (rF q)
def smallF (q : SpreadData) : Prop := ∀ A ∈ (leftF q).powersetCard (rF q), ((tauF q A).card : ℝ) ≤ phiF q
def jSetF (q : SpreadData) : Finset ℕ := (indicesF q).filter (fun j => chiF q j q.U ⊆ overF q)
def jF (q : SpreadData) : ℕ := leastCost (jSetF q) (fun j => (chiF q j q.U).card)
def interF (q : SpreadData) : Finset ℕ := leftF q ∩ chiF q (jF q) q.U
def lexAF (q : SpreadData) (A : Finset ℕ) : Prop := A ∈ (interF q).powersetCard (rF q) ∧ ∀ B ∈ (interF q).powersetCard (rF q), A = B ∨ ∃ i ∈ A, i ∉ B ∧ ∀ j ∈ B, j < i → j ∈ A
def largeF (q : SpreadData) (A : Finset ℕ) : Prop := A ∈ (leftF q).powersetCard (rF q) ∧ phiF q < (tauF q A).card
def betweenF (q : SpreadData) (A : Finset ℕ) : Finset (Finset ℕ) := (leftF q).powerset.filter (fun B => A ⊆ B)
def fiberF (q : SpreadData) (A B : Finset ℕ) : Finset ℕ := (tauF q A).filter (fun y => B = chiF q y q.U ∩ leftF q)
def averageNF (q : SpreadData) (A : Finset ℕ) : ℝ := meanF (betweenF q A) (fun B => meanF (availF q) (fun V => (fiberF {q with V := V} A B).card))
def remainingF (q : SpreadData) (A : Finset ℕ) : Finset (Finset ℕ) := (availF q).filter (fun V => thresholdF q A.card < (tauF {q with V := V} A).card)
def rareF (q : SpreadData) (A : Finset ℕ) : ℝ := (↑(remainingF q A).card : ℝ) / binF q
def momentF (q : SpreadData) (A : Finset ℕ) (c : ℝ) : ℝ := meanF (betweenF q A) (fun B => q.r^(q.k-B.card) * c^(lF q-B.card))
def coverF (q : SpreadData) : Finset (Finset ℕ) := (universeF q).powerset.filter (fun W => q.U ⊆ W ∧ q.v ≤ (W \ q.U).card ∧ (W \ q.U).card ≤ q.v + lF q)
def unaryF (n : ℕ) : List Bool := List.replicate n false ++ [true]
def longerF (t N : ℕ) (E : ℕ → List Bool) : Prop := ∀ i < t, (E i).length < N
def prefixLenF (t : ℕ) (p : ℕ → ℝ) (E : ℕ → List Bool) : ℝ := ∑ i ∈ Finset.range t, p i * (E i).length
def ancF (u v : List Bool) : Prop := ∃ tail : List Bool, v = u ++ tail
def reducedMeanF (q : SpreadData) (I : Finset ℕ) (w : ℕ) : ℝ := meanF I (fun i => meanF (sizesF q w) (fun W => (chiF q i W).card))
def goalF (κ : ℝ) : Prop := ∀ q : SpreadData, indF q → q.κ = κ → q.r > 6 → ∀ w ≤ q.n, scaleF q q.m ≤ w → decayF q q.m w
def indStepF (q : SpreadData) : Prop := decayF q (q.m-1) q.u → decayF q q.m (q.u+q.v)
def freqF (q : SpreadData) (x : ℕ) : ℝ := ((indicesF q).filter (fun i => x ∈ q.S i)).card
def ratioF (a b : ℝ) : Prop := 0 < a ∧ 0 < b ∧ a/b ≤ 2/3
def paddedF (q : SpreadData) (W : Finset ℕ) : Finset (Bool × ℕ) := ((W \ q.U).image (fun x => (false,x))) ∪ ((Finset.range (q.v+lF q-(W \ q.U).card)).image (fun i => (true,i)))
def coverCostF (q : SpreadData) : ℝ := bitsLog (binF q * ((q.n:ℝ)/q.v)^lF q) + 1
def caseCostF (q : SpreadData) : ℝ := 1 + (lF q + 1 : ℝ) + coverCostF q + lF q + (rF q + 1 : ℝ) + (bitsLog (phiF q) + 1) + lF q
def otherCostF (q : SpreadData) : ℝ := 1 + (bitsLog (q.r^q.k) + 1) + lF q + (bitsLog (binF q) + bitsLog (6/q.ρ)*lF q + 1)
def tagF (q : SpreadData) : Bool := if smallF q then false else true
def hitsBF (q : SpreadData) (B : Finset ℕ) : Finset ℕ := (indicesF q).filter (fun y => B = chiF q y q.U ∩ leftF q ∧ (chiF q y q.U).card = lF q)
def possF (q : SpreadData) (A : Finset ℕ) : Prop := A ∈ (leftF q).powersetCard (rF q)
def probF (q : SpreadData) (z : Finset ℕ) : ℝ := rateF (availF q) (fun V => z ⊆ V)
def ratioVF (q : SpreadData) : ℝ := q.v / ((q.n:ℝ) - q.u - q.k)
#record reading : ∃ β : ℝ, 1 < β ∧ targetF β := by
  declarative
    have step_1 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → winnerF q q.x W ∈ eligibleF q q.x W ∧ chiF q q.x W = q.S (winnerF q q.x W) \ W ∧ ∀ j ∈ eligibleF q q.x W, (chiF q q.x W).card ≤ (q.S j \ W).card
    have step_2 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → ∀ j ∈ eligibleF q q.x W, (q.S j \ W).card = (chiF q q.x W).card → winnerF q q.x W ≤ j
    have step_3 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → q.x ∈ eligibleF q q.x W
    have step_4 : ∀ n : ℕ, ∀ S : Finset ℕ, S ⊆ Finset.range n → ∃ q : SpreadData, q.n = n ∧ q.ell = 2 ∧ q.S 0 = S ∧ q.S 1 = S
    have step_5 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → q.U ⊆ W → (chiF q q.x W).card ≤ (leftF q).card
    have step_6 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → q.U ⊆ W → ∀ j ∈ eligibleF q q.x q.U, j ∈ eligibleF q q.x W ∧ (q.S j \ W).card ≤ (q.S j \ q.U).card
    have step_7 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → chiF q q.x W ⊆ q.S q.x
    have step_8 : ∀ q : SpreadData, q.x ∈ indicesF q → ∀ W : Finset ℕ, W ⊆ universeF q → chiF q q.x W = ∅ ↔ ∃ j ∈ indicesF q, q.S j ⊆ W
    have step_9 : ∀ β : ℝ, targetF β → ∀ q : SpreadData, q.β = β → setupF q → ∀ w ≤ q.n, q.γ*q.n ≤ w → rateF ((indicesF q) ×ˢ (sizesF q w)) (fun z => 0 < (chiF q z.1 z.2).card) < q.ε
    have step_10 : ∀ t : ℕ, ∀ E : ℕ → List Bool, prefixF (Finset.range t) E ↔ ∀ i < t, ∀ j < t, i ≠ j → ¬ ancF (E i) (E j)
    have step_11 : ∀ t : ℕ, ∀ E : ℕ → List Bool, ∃ node : Fin t → List Bool, ∀ i : Fin t, node i = E i.val
    have step_12 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∀ i < t, ∀ j < t, ancF (E i) (E j) → i = j
    have step_13 : ∀ t : ℕ, ∀ p : ℕ → ℝ, distF t p → ∃ E : ℕ → List Bool, prefixF (Finset.range t) E ∧ prefixLenF t p E ≤ entropyF t p + 1
    have step_14 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∀ p : ℕ → ℝ, distF t p → entropyF t p ≤ prefixLenF t p E
    have step_15 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → entropyF t (fun _ => 1/(t:ℝ)) = bitsLog t ∧ prefixLenF t (fun _ => 1/(t:ℝ)) E = avgLengthF t E
    Hint "The proof is short, so we include it here."
    have step_16 : ∀ z : ℝ, bitsLog z = Real.log z / Real.log 2
    have step_17 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∃ len : ℕ → ℕ, ∀ i < t, len i = (E i).length
    have step_18 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → bitsLog t ≤ avgLengthF t E
    have step_19 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → bitsLog t - avgLengthF t E = meanF (Finset.range t) (fun i => bitsLog (t * (2:ℝ)^(-(E i).length:ℤ))) ∧ bitsLog t - avgLengthF t E ≤ bitsLog (kraftF t E)
    have step_20 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → bitsLog (kraftF t E) ≤ 0
    have step_21 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∃ N : ℕ, longerF t N E ∧ ∀ s ∈ (Finset.range N).powerset, rateF (Finset.range N).powerset (fun u => u = s) = (2:ℝ)^(-(N:ℤ))
    have step_22 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∀ N : ℕ, longerF t N E → prefixPrF t N E = kraftF t E
    have step_23 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → 1 < t → (2:ℝ)^(-(E (t-1)).length:ℤ) < kraftF t E
    have step_24 : ∀ t : ℕ, 0 < t → ∀ E : ℕ → List Bool, prefixF (Finset.range t) E → ∀ N : ℕ, longerF t N E → prefixPrF t N E ≤ 1 ∧ bitsLog t - avgLengthF t E ≤ 0
    have step_25 : ∀ q : SpreadData, setupF q → 1 < q.β → ∀ w ≤ q.n, ∃ f : ℕ → ℕ, reductionF q f ∧ spreadF (shortenedF q f) ∧ expectedF q w ≤ expectedF (shortenedF q f) w
    have step_26 : ∀ q : SpreadData, setupF q → 1 < q.β → ∀ w ≤ q.n, ∀ I : Finset (Finset ℕ), I = (indicesF q).powersetCard ⌈q.r^q.k⌉₊ → meanF I (fun J => reducedMeanF q J w) = expectedF q w ∧ ∃ J ∈ I, expectedF q w ≤ reducedMeanF q J w
    have step_27 : ∃ κ : ℝ, 1 < κ ∧ goalF κ
    have step_28 : ∀ κ : ℝ, 1 < κ → goalF κ → ∃ α : ℝ, 1 < α ∧ ∀ q : SpreadData, setupF q → q.β = α → q.ell = ⌈q.r^q.k⌉₊ → q.κ = κ → ∀ w ≤ q.n, q.γ*q.n ≤ w → decayF q ⌊q.r*q.γ/κ⌋₊ w ∧ q.k * (2/3:ℝ)^⌊α*bitsLog (q.k/q.ε)/κ⌋₊ < q.ε
    have step_29 : ∀ q : SpreadData, setupF q → 1 < q.β → ∀ α : ℝ, α = q.β → ⌊q.r*q.γ/q.κ⌋₊ = ⌊α*bitsLog (q.k/q.ε)/q.κ⌋₊
    have step_30 : ∀ P : ℕ → Prop, P 0 → (∀ m : ℕ, P m → P (m+1)) → ∀ m : ℕ, P m
    have step_31 : ∀ q : SpreadData, setupF q → 1 < q.β → ∀ w ≤ q.n, decayF q 0 w
    have step_32 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → (q.κ*q.n/q.r - 1 ≤ q.v ∧ q.κ*q.n/(2*q.r) ≤ q.κ*q.n/q.r - 1) ∧ ∀ W ∈ sizesF q (q.u+q.v), meanF (sizesF q q.u) (fun U => rateF (availF {q with U := U}) (fun V => U ∪ V = W)) = 1 / ((sizesF q (q.u+q.v)).card:ℝ)
    have step_33 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → q.κ/2 ≤ q.r*q.v/q.n
    have step_34 : ∀ q : SpreadData, setupF q → 1 < q.β → 6 < q.r → 6 < (q.n:ℝ)/q.k
    have step_35 : ∀ q : SpreadData, setupF q → 1 < q.β → 6 < q.r → (q.n:ℝ)/q.k ≤ 6 → ∃ x ∈ universeF q, q.r^(q.k-1) < q.r^q.k/6 ∧ q.r^q.k/6 ≤ q.r^q.k*q.k/q.n ∧ q.r^q.k*q.k/q.n ≤ freqF q x
    have step_36 : ∀ q : SpreadData, setupF q → 1 < q.β → ∃ x ∈ universeF q, q.r^q.k*q.k/q.n ≤ freqF q x
    have step_37 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → (q.n:ℝ)/3 ≤ (q.n:ℝ)-q.u-q.k
    have step_38 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ A : Finset ℕ, possF q A → (((tauF q A).image (fun y => chiF q y q.U)).card:ℝ) ≤ phiF q
    have step_39 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → (∀ U ∈ sizesF q q.u, contractF {q with U := U}) → indStepF q
    have step_40 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → expectedF q (q.u+q.v) = meanF (sizesF q q.u) (fun U => meanNext {q with U := U}) ∧ (expectedF q (q.u+q.v) ≤ (2/3:ℝ)*expectedF q q.u → indStepF q)
    have step_41 : ∀ q : SpreadData, blockF q → 6 < q.r → 2 < q.κ → 1 < q.β → ∀ U ∈ sizesF q q.u, fixedF {q with U := U}
    have step_42 : ∀ q : SpreadData, fixedF q → (∃ i ∈ indicesF q, chiF q i q.U = ∅) → meanNext q = 0 ∧ expectedAt q q.U = 0 ∧ contractF q
    have step_43 : ∀ q : SpreadData, activeF q → (∀ x ∈ indicesF q, 1 ≤ (chiF q x q.U).card) ∧ 1 ≤ expectedAt q q.U
    have step_44 : ∀ q : SpreadData, activeF q → q.r^q.k * binF q ≤ (pairF q).card
    have step_45 : ∀ q : SpreadData, activeF q → ∀ E : ℕ × Finset ℕ → List Bool, prefixF (pairF q) E → baseF q ≤ meanF (pairF q) (fun z => (E z).length)
    have step_46 : ∀ q : SpreadData, activeF q → ∃ E : ℕ × Finset ℕ → List Bool, prefixF (pairF q) E
    have step_47 : ∀ q : SpreadData, pointF q → ∀ a b : ℝ, budgetF q a b = baseF q + a*lF q - b*rF q
    have step_48 : ∃ a b : ℝ, ratioF a b ∧ ∀ q : SpreadData, activeF q → q.κ ≥ 2*2^b → savesF q a b
    have step_49 : ∀ q : SpreadData, activeF q → ∀ a b : ℝ, ratioF a b → savesF q a b → baseF q ≤ baseF q + a*expectedAt q q.U - b*meanNext q ∧ contractF q
    have step_50 : ∀ q : SpreadData, activeF q → ∀ a b : ℝ, 0 < b → baseF q ≤ baseF q + a*expectedAt q q.U - b*meanNext q → meanNext q ≤ a/b*expectedAt q q.U
    have step_51 : ∀ q : SpreadData, pointF q → ∀ A : Finset ℕ, possF q A → (∀ y : ℕ, y ∈ tauF q A ↔ y ∈ indicesF q ∧ A ⊆ chiF q y q.U ∧ chiF q y q.U ⊆ q.V ∪ leftF q ∧ (chiF q y q.U).card = lF q) ∧ phiF q = thresholdF q (rF q)
    have step_52 : ∀ q : SpreadData, pointF q → smallF q ↔ ∀ A : Finset ℕ, possF q A → ((tauF q A).card:ℝ) ≤ phiF q
    have step_53 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → tagF q = false
    have step_54 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∃ w : List Bool, w = unaryF (lF q) ∧ w.count false = lF q
    have step_55 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → unaryF (lF q) = List.replicate (lF q) false ++ [true] ∧ (unaryF (lF q)).length = lF q + 1
    have step_56 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → overF q ∈ coverF q
    have step_57 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ((coverF q).card = ∑ i ∈ Finset.range (lF q+1), Nat.choose (q.n-q.u) (q.v+i)) ∧ (coverF q).card ≤ Nat.choose (q.n-q.u+lF q) (q.v+lF q) ∧ (Nat.choose (q.n-q.u+lF q) (q.v+lF q):ℝ) ≤ binF q * ((q.n:ℝ)/q.v)^lF q
    have step_58 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → Set.InjOn (paddedF q) (↑(coverF q)) ∧ ∀ W ∈ coverF q, (paddedF q W).card = q.v+lF q
    have step_59 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → canCode (coverF q) (coverCostF q)
    have step_60 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → jF q ∈ jSetF q ∧ ∀ j ∈ jSetF q, (chiF q (jF q) q.U).card ≤ (chiF q j q.U).card
    have step_61 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ j ∈ jSetF q, (chiF q j q.U).card = (chiF q (jF q) q.U).card → jF q ≤ j
    have step_62 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → q.x ∈ jSetF q ∧ (chiF q (jF q) q.U).card ≤ lF q
    have step_63 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → interF q ∈ (chiF q (jF q) q.U).powerset
    have step_64 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → canCode (chiF q (jF q) q.U).powerset (lF q)
    have step_65 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → interF q ⊆ q.S q.x
    have step_66 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → rF q ≤ (interF q).card
    have step_67 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∃ h ∈ indicesF q, chiF q (jF q) q.U = q.S h \ q.U
    have step_68 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ h ∈ indicesF q, chiF q (jF q) q.U = q.S h \ q.U → (q.S h \ q.U) ⊆ leftF q ∪ wholeF q ∧ q.S h ⊆ leftF q ∪ wholeF q ∧ leftF q ∪ wholeF q ⊆ q.S q.x ∪ wholeF q
    have step_69 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ h ∈ indicesF q, chiF q (jF q) q.U = q.S h \ q.U → rF q ≤ (q.S h \ wholeF q).card ∧ (q.S h \ wholeF q).card = ((q.S h \ wholeF q) ∩ (leftF q \ wholeF q)).card ∧ (q.S h \ wholeF q).card ≤ (interF q).card
    have step_70 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∃ A : Finset ℕ, lexAF q A
    have step_71 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → (unaryF (rF q)).length = rF q + 1 ∧ rF q + 1 ≤ lF q + 1 ∧ lF q + 1 ≤ 2*lF q
    have step_72 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ A : Finset ℕ, lexAF q A → q.x ∈ tauF q A ∧ canCode (tauF q A) (bitsLog (phiF q)+1) ∧ bitsLog (phiF q)+1 = bitsLog (q.r^q.k * (q.ρ*q.v/q.n)^lF q * ((q.v:ℝ)*q.r/q.n)^(-(rF q:ℤ)))+1
    have step_73 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ V : Finset ℕ, leftF {q with V := V} = leftF q
    have step_74 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → wholeF q ∩ leftF q ∈ (leftF q).powerset
    have step_75 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → ∀ V ∈ availF q, q.U ∪ V ∪ leftF q = overF q → (q.U ∪ V) ∩ leftF q = wholeF q ∩ leftF q → q.U ∪ V = wholeF q ∧ V = q.V
    have step_76 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → wholeF q = (overF q \ leftF q) ∪ (wholeF q ∩ leftF q)
    have step_77 : ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → canCode (leftF q).powerset (lF q)
    have step_78 : ∃ c : ℝ, ∀ q : SpreadData, pointF q → 1 < q.ρ → smallF q → caseCostF q ≤ budgetF q (c + bitsLog q.ρ) (bitsLog (q.κ/2))
    have step_79 : ∀ q : SpreadData, pointF q → ¬ smallF q → ∃ A : Finset ℕ, largeF q A
    have step_80 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → tagF q = true
    have step_81 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → q.x ∈ indicesF q
    have step_82 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → canCode (indicesF q) (bitsLog (q.r^q.k)+1)
    have step_83 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ V ∈ availF q, chiF {q with V := V} q.x q.U = leftF q
    have step_84 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → A ∈ (leftF q).powerset
    have step_85 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → canCode (leftF q).powerset (lF q)
    have step_86 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → q.V ∈ remainingF q A ∧ ∀ y ∈ tauF q A, (chiF q y q.U \ leftF q) ⊆ q.V
    have step_87 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → phiF q = thresholdF q A.card
    have step_88 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ((remainingF q A).card:ℝ) ≤ binF q * (6/q.ρ)^lF q
    have step_89 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ((betweenF q A) ×ˢ (availF q)).Nonempty
    have step_90 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, ∀ V ∈ availF q, rateF ((betweenF q A) ×ˢ (availF q)) (fun z => z = (B,V)) = (1/((betweenF q A).card:ℝ))*(1/binF q)
    have step_91 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, fiberF q A B ⊆ tauF q A
    have step_92 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, (fiberF q A B).card = ((indicesF q).filter (fun y => B = chiF q y q.U ∩ leftF q ∧ y ∈ tauF q A)).card
    have step_93 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → averageNF q A ≤ momentF q A (ratioVF q)
    have step_94 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, ((hitsBF q B).card:ℝ) ≤ q.r^(q.k-B.card)
    have step_95 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, ∀ y ∈ hitsBF q B, (chiF q y q.U \ leftF q) = (chiF q y q.U \ B) ∧ probF q (chiF q y q.U \ B) ≤ ratioVF q ^ (lF q-B.card)
    have step_96 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ i < q.v, ((q.v:ℝ)-i)/((q.n:ℝ)-q.u-i) ≤ (q.v:ℝ)/((q.n:ℝ)-q.u)
    have step_97 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → (q.n:ℝ)/3 ≤ (q.n:ℝ)-q.u-q.k
    have step_98 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → momentF q A (ratioVF q) ≤ momentF q A (3*q.v/(q.n:ℝ)) ∧ momentF q A (3*q.v/(q.n:ℝ)) ≤ q.r^q.k * (3*q.v/(q.n:ℝ))^lF q * ((q.v:ℝ)*q.r/q.n)^(-(rF q:ℤ))
    have step_99 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ B ∈ betweenF q A, rF q ≤ B.card
    have step_100 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → rareF q A * (2:ℝ)^(-(lF q:ℤ)) * phiF q ≤ averageNF q A
    have step_101 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → ∀ V ∈ availF q, ∀ y ∈ tauF {q with V := V} A, (2:ℝ)^(-(lF q:ℤ)) ≤ rateF (betweenF q A) (fun B => y ∈ fiberF {q with V := V} A B)
    have step_102 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → rareF q A ≤ (6/q.ρ)^lF q
    have step_103 : ∀ q : SpreadData, pointF q → 1 < q.ρ → ∀ A : Finset ℕ, largeF q A → canCode (remainingF q A) (bitsLog (binF q) + bitsLog (6/q.ρ)*lF q+1)
    have step_104 : ∃ c' : ℝ, ∀ c : ℝ, ∀ q : SpreadData, pointF q → 1 < q.ρ → ¬ smallF q → 0 ≤ 2*bitsLog q.ρ+c-c' → otherCostF q ≤ baseF q + (bitsLog (1/q.ρ)+c')*lF q ∧ baseF q + (bitsLog (1/q.ρ)+c')*lF q ≤ budgetF q (bitsLog q.ρ+c) (2*bitsLog q.ρ+c-c')
    have step_105 : ∀ c c' : ℝ, ∃ ρ : ℝ, 1 < ρ ∧ ratioF (bitsLog ρ+c) (2*bitsLog ρ+c-c') ∧ ∃ κ : ℝ, 2 < κ ∧ 2*bitsLog ρ+c-c' ≤ bitsLog (κ/2)
    conclude
