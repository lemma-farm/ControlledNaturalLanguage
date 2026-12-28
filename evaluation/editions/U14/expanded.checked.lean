import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open Set
open scoped BigOperators
def netOut {V : Type} [Fintype V] (f : V → V → ℝ) (v : V) : ℝ := (∑ w, f v w) - ∑ u, f u v
def conserves {V : Type} [Fintype V] (s t : V) (f : V → V → ℝ) : Prop := ∀ v : V, v ≠ s → v ≠ t → (∑ u, f u v) = ∑ w, f v w
def offEdgesZero {V : Type} [DecidableEq V] (E : Finset (V × V)) (f : V → V → ℝ) : Prop := ∀ u v : V, (u, v) ∉ E → f u v = 0
def isFeasible {V : Type} [Fintype V] (s t : V) (c f : V → V → ℝ) : Prop := conserves s t f ∧ ∀ u v : V, 0 ≤ f u v ∧ f u v ≤ c u v
def sourceValue {V : Type} [Fintype V] (s : V) (f : V → V → ℝ) : ℝ := netOut f s
def maximumFlow {V : Type} [Fintype V] (s t : V) (c f : V → V → ℝ) : Prop := isFeasible s t c f ∧ ∀ g : V → V → ℝ, isFeasible s t c g → sourceValue s g ≤ sourceValue s f
def separatingCut {V : Type} [Fintype V] [DecidableEq V] (s t : V) (S T : Finset V) : Prop := S ∪ T = Finset.univ ∧ Disjoint S T ∧ s ∈ S ∧ t ∈ T
def acrossCut {V : Type} (f : V → V → ℝ) (S T : Finset V) : ℝ := ∑ u ∈ S, ∑ v ∈ T, f u v
def minimumCut {V : Type} [Fintype V] [DecidableEq V] (s t : V) (c : V → V → ℝ) (S T : Finset V) : Prop := separatingCut s t S T ∧ ∀ U W : Finset V, separatingCut s t U W → acrossCut c S T ≤ acrossCut c U W
def flowEqualsCut {V : Type} [Fintype V] [DecidableEq V] (s t : V) (c : V → V → ℝ) : Prop := ∃ (f : V → V → ℝ) (S T : Finset V), maximumFlow s t c f ∧ minimumCut s t c S T ∧ sourceValue s f = acrossCut c S T
def reducedEdges {V : Type} [DecidableEq V] (E : Finset (V × V)) : Prop := ∀ u v : V, (u, v) ∈ E → (v, u) ∉ E
def splitCapacity {V : Type} [DecidableEq V] (c : V → V → ℝ) (a b : V ⊕ (V × V)) : ℝ := match a, b with | Sum.inl u, Sum.inr p => if u = p.1 then c p.1 p.2 else 0 | Sum.inr p, Sum.inl v => if v = p.2 then c p.1 p.2 else 0 | _, _ => 0
def splitEdges {V : Type} [Fintype V] [DecidableEq V] (E : Finset (V × V)) : Finset ((V ⊕ (V × V)) × (V ⊕ (V × V))) := (E.image (fun p => (Sum.inl p.1, Sum.inr p))) ∪ (E.image (fun p => (Sum.inr p, Sum.inl p.2)))
def sideLift {V : Type} [Fintype V] [DecidableEq V] (S : Finset V) : Finset (V ⊕ (V × V)) := Finset.univ.filter (fun x : V ⊕ (V × V) => (match x with | Sum.inl v => v | Sum.inr p => p.1) ∈ S)
def sideTrace {V : Type} [Fintype V] [DecidableEq V] (S : Finset (V ⊕ (V × V))) : Finset V := Finset.univ.filter (fun v => Sum.inl v ∈ S)
def resCap {V : Type} [DecidableEq V] (E : Finset (V × V)) (c f : V → V → ℝ) (u v : V) : ℝ := if (u, v) ∈ E then c u v - f u v else if (v, u) ∈ E then f v u else 0
def resReach {V : Type} (r : V → V → ℝ) (s t : V) : Prop := Relation.ReflTransGen (fun x y => 0 < r x y) s t
def pathEdges {V : Type} [DecidableEq V] (p : List V) : Finset (V × V) := (p.zip p.tail).toFinset
def augmenting {V : Type} [DecidableEq V] (r : V → V → ℝ) (s t : V) (p : List V) : Prop := p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ (pathEdges p).Nonempty ∧ ∀ e ∈ pathEdges p, 0 < r e.1 e.2
def bottleneck {V : Type} [DecidableEq V] (r : V → V → ℝ) (p : List V) (a : ℝ) : Prop := (∃ e ∈ pathEdges p, r e.1 e.2 = a) ∧ ∀ e ∈ pathEdges p, a ≤ r e.1 e.2
def pushPath {V : Type} [DecidableEq V] (E : Finset (V × V)) (f : V → V → ℝ) (p : List V) (a : ℝ) (u v : V) : ℝ := if (u, v) ∈ E then (if (u, v) ∈ pathEdges p then f u v + a else if (v, u) ∈ pathEdges p then f u v - a else f u v) else 0
#record reading (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)) (s t : V) (hst : s ≠ t) (hloop : ∀ v : V, (v, v) ∉ E) (c : V → V → ℝ) (hc : ∀ u v : V, 0 ≤ c u v) (hcE : offEdgesZero E c) : flowEqualsCut s t c := by
  declarative
    let flow : (V → V → ℝ) → Prop := fun f => offEdgesZero E f ∧ conserves s t f
    have step_1 : ∀ f : V → V → ℝ, flow f → ∀ v : V, v ≠ s → v ≠ t → (∑ u, f u v) = ∑ w, f v w
    have step_2 : ∀ f : V → V → ℝ, flow f → ∀ u v : V, (u, v) ∉ E → f u v = 0
    have step_3 : ∀ f : V → V → ℝ, sourceValue s f = (∑ w, f s w) - ∑ u, f u s
    claim sinkValue : ∀ f : V → V → ℝ, flow f → sourceValue s f = (∑ u, f u t) - ∑ w, f t w :=
      intro f hf
      let printed : V → ℝ := fun v => (∑ u, f u v) - ∑ w, f v w
      have step_4 : ∀ v : V, netOut f v = -printed v
      have step_5 : (∀ v : V, v ≠ s → v ≠ t → printed v = 0) ∧ (∑ v, printed v) = printed s + printed t
      have step_6 : ∑ v, printed v = 0
      have step_7 : (∑ v, ∑ u, f u v) = (∑ u, ∑ v, f u v)
      have step_8 : sourceValue s f = printed s ∧ printed s = -printed t
      have step_9 : sourceValue s f = netOut f s ∧ netOut f s = -netOut f t
      conclude
    have step_10 : ∀ f : V → V → ℝ, isFeasible s t c f ↔ flow f ∧ ∀ u v : V, (u, v) ∈ E → 0 ≤ f u v ∧ f u v ≤ c u v
    let feasibleSet : Set (V → V → ℝ) := {f | isFeasible s t c f}
    let saturates : (V → V → ℝ) → V → V → Prop := fun f u v => f u v = c u v
    let avoids : (V → V → ℝ) → V → V → Prop := fun f u v => f u v = 0
    have step_11 : ∀ f : V → V → ℝ, maximumFlow s t c f ↔ f ∈ feasibleSet ∧ ∀ g ∈ feasibleSet, sourceValue s g ≤ sourceValue s f
    let figCap : Fin 6 → Fin 6 → ℝ := ![![0, 20, 10, 0, 0, 0], ![0, 0, 10, 5, 0, 0], ![0, 0, 0, 0, 10, 0], ![0, 0, 15, 0, 0, 15], ![0, 0, 0, 10, 0, 20], ![0, 0, 0, 0, 0, 0]]
    let figFlow : Fin 6 → Fin 6 → ℝ := ![![0, 10, 0, 0, 0, 0], ![0, 0, 10, 0, 0, 0], ![0, 0, 0, 0, 10, 0], ![0, 0, 0, 0, 0, 5], ![0, 0, 0, 5, 0, 5], ![0, 0, 0, 0, 0, 0]]
    let figEdges : Finset (Fin 6 × Fin 6) := {(0, 1), (0, 2), (1, 2), (1, 3), (3, 2), (2, 4), (4, 3), (3, 5), (4, 5)}
    have step_12 : isFeasible 0 5 figCap figFlow ∧ sourceValue 0 figFlow = 10
    Hint "10.2 Cuts"
    have step_13 : ∀ S T : Finset V, separatingCut s t S T ↔ S ∪ T = Finset.univ ∧ S ∩ T = ∅ ∧ s ∈ S ∧ t ∈ T
    have step_14 : ∀ S T : Finset V, acrossCut c S T = ∑ u ∈ S, ∑ v ∈ T, c u v
    have step_15 : ∀ u v : V, (u, v) ∉ E → c u v = 0
    have step_16 : ∀ (S T : Finset V) (b : V → V → ℝ), separatingCut s t S T → (∀ u ∈ S, ∀ v ∈ T, b u v = c u v) → acrossCut b S T = acrossCut c S T
    have step_17 : acrossCut figCap {0, 1, 2} {3, 4, 5} ≠ acrossCut figCap {3, 4, 5} {0, 1, 2} ∨ ∃ b : Fin 2 → Fin 2 → ℝ, (∀ i j, 0 ≤ b i j) ∧ acrossCut b {0} {1} ≠ acrossCut b {1} {0}
    have step_18 : ∀ S T : Finset V, minimumCut s t c S T ↔ separatingCut s t S T ∧ ∀ U W : Finset V, separatingCut s t U W → acrossCut c S T ≤ acrossCut c U W
    have step_19 : separatingCut (0 : Fin 6) 5 {0, 1, 2} {3, 4, 5} ∧ acrossCut figCap {0, 1, 2} {3, 4, 5} = 5 + 10 ∧ acrossCut figCap {0, 1, 2} {3, 4, 5} = 15
    have step_20 : ∀ S T : Finset V, minimumCut s t c S T → ∀ f : V → V → ℝ, isFeasible s t c f → (∀ u ∈ S, ∀ v ∈ T, f u v = 0) → sourceValue s f ≤ 0
    claim cutBound : ∀ (f : V → V → ℝ) (S T : Finset V), isFeasible s t c f → separatingCut s t S T → sourceValue s f ≤ acrossCut c S T ∧ (sourceValue s f = acrossCut c S T ↔ (∀ u ∈ S, ∀ v ∈ T, saturates f u v) ∧ (∀ v ∈ T, ∀ u ∈ S, avoids f v u)) :=
      intro f S T hf hcut
      have step_21 : sourceValue s f = netOut f s
      have step_22 : netOut f s = ∑ v ∈ S, netOut f v
      have step_23 : (∑ v ∈ S, netOut f v) = (∑ v ∈ S, ∑ w, f v w) - (∑ v ∈ S, ∑ u, f u v)
      have step_24 : (∑ v ∈ S, ∑ w, f v w) - (∑ v ∈ S, ∑ u, f u v) = (∑ v ∈ S, ∑ w ∈ Sᶜ, f v w) - (∑ v ∈ S, ∑ u ∈ Sᶜ, f u v)
      have step_25 : (∑ v ∈ S, ∑ w ∈ Sᶜ, f v w) - (∑ v ∈ S, ∑ u ∈ Sᶜ, f u v) = acrossCut f S T - acrossCut f T S
      have step_26 : acrossCut f S T - acrossCut f T S ≤ acrossCut f S T
      have step_27 : acrossCut f S T ≤ ∑ v ∈ S, ∑ w ∈ T, c v w
      have step_28 : (∑ v ∈ S, ∑ w ∈ T, c v w) = acrossCut c S T
      have step_29 : sourceValue s f = acrossCut c S T → acrossCut f S T - acrossCut f T S = acrossCut f S T ∧ acrossCut f S T = acrossCut c S T
      have step_30 : ∀ v ∈ S, v ≠ s → netOut f v = 0
      have step_31 : (∑ v ∈ S, ∑ w ∈ S, f v w) - (∑ v ∈ S, ∑ u ∈ S, f u v) = 0
      have step_32 : acrossCut f S T - acrossCut f T S = acrossCut f S T ↔ ∀ v ∈ T, ∀ u ∈ S, avoids f v u
      have step_33 : acrossCut f S T = acrossCut c S T ↔ ∀ u ∈ S, ∀ v ∈ T, saturates f u v
      conclude
    have step_34 : ∀ (g : V → V → ℝ) (S T : Finset V), (∀ u ∈ S, ∀ v ∈ T, 0 ≤ g u v) → (acrossCut g S T = 0 ↔ ∀ u ∈ S, ∀ v ∈ T, g u v = 0)
    have step_35 : ∀ (f : V → V → ℝ) (S T : Finset V), isFeasible s t c f → separatingCut s t S T → sourceValue s f = acrossCut c S T → maximumFlow s t c f ∧ minimumCut s t c S T
    Hint "10.3 The Maxflow-Mincut Theorem"
    Hint "This is the famous Maxflow-Mincut Theorem, first proved by Lester Ford (of shortest-path fame) and Delbert Fulkerson in 1954 and independently by Peter Elias, Amiel Feinstein, and Claude Shannon (of information-theory and maze-solving-robot fame) in 1956."
    Hint "Ford and Fulkerson proved this theorem as follows."
    let reduced : Prop := reducedEdges E
    have step_36 : reduced → ∀ u v : V, c u v = 0 ∨ c v u = 0
    let Esub : Finset ((V ⊕ (V × V)) × (V ⊕ (V × V))) := splitEdges E
    let Csub : (V ⊕ (V × V)) → (V ⊕ (V × V)) → ℝ := splitCapacity c
    let s₀ : V ⊕ (V × V) := Sum.inl s
    let t₀ : V ⊕ (V × V) := Sum.inl t
    have step_37 : reducedEdges Esub ∧ offEdgesZero Esub Csub ∧ ∀ u v : V, (u, v) ∈ E → Csub (Sum.inl u) (Sum.inr (u, v)) = c u v ∧ Csub (Sum.inr (u, v)) (Sum.inl v) = c u v
    have step_38 : ∀ z : ℝ, (∃ f : V → V → ℝ, maximumFlow s t c f ∧ sourceValue s f = z) ↔ ∃ g : (V ⊕ (V × V)) → (V ⊕ (V × V)) → ℝ, maximumFlow s₀ t₀ Csub g ∧ sourceValue s₀ g = z
    have step_39 : ∀ z : ℝ, (∃ S T : Finset V, minimumCut s t c S T ∧ acrossCut c S T = z) ↔ ∃ U W : Finset (V ⊕ (V × V)), minimumCut s₀ t₀ Csub U W ∧ acrossCut Csub U W = z
    have step_40 : ∀ g : (V ⊕ (V × V)) → (V ⊕ (V × V)) → ℝ, isFeasible s₀ t₀ Csub g → ∀ u v : V, (u, v) ∈ E → g (Sum.inl u) (Sum.inr (u, v)) = g (Sum.inr (u, v)) (Sum.inl v)
    have step_41 : ∀ S T : Finset V, separatingCut s t S T → separatingCut s₀ t₀ (sideLift S) (sideLift T) ∧ acrossCut Csub (sideLift S) (sideLift T) = acrossCut c S T
    have step_42 : ∀ U W : Finset (V ⊕ (V × V)), separatingCut s₀ t₀ U W → separatingCut s t (sideTrace U) (sideTrace W) ∧ acrossCut c (sideTrace U) (sideTrace W) ≤ acrossCut Csub U W
    have step_43 : ∀ (d : Fin 2 → Fin 2 → ℝ), d 0 1 = 10 → d 1 0 = 7 → splitCapacity d (Sum.inl 0) (Sum.inr (0, 1)) = 10 ∧ splitCapacity d (Sum.inr (0, 1)) (Sum.inl 1) = 10 ∧ splitCapacity d (Sum.inl 1) (Sum.inr (1, 0)) = 7 ∧ splitCapacity d (Sum.inr (1, 0)) (Sum.inl 0) = 7
    claim reducedTheorem : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (D : Finset (Y × Y)) (a b : Y) (k : Y → Y → ℝ), a ≠ b → reducedEdges D → offEdgesZero D k → (∀ u v, 0 ≤ k u v) → flowEqualsCut a b k :=
      intro Y fy dy D a b k hab hred hkD hk
      claim alternatives : ∀ f : Y → Y → ℝ, isFeasible a b k f → (¬ maximumFlow a b k f) ∨ ∃ S T : Finset Y, maximumFlow a b k f ∧ minimumCut a b k S T ∧ sourceValue a f = acrossCut k S T :=
        intro f hf
        let r : Y → Y → ℝ := resCap D k f
        have step_44 : ∀ u v : Y, r u v = if (u, v) ∈ D then k u v - f u v else if (v, u) ∈ D then f v u else 0
        have step_45 : ∀ u v : Y, (u, v) ∈ D → ∀ d : ℝ, 0 ≤ d → (d ≤ r u v ↔ f u v + d ≤ k u v)
        have step_46 : ∀ u v : Y, 0 ≤ r u v
        have step_47 : ∀ u v : Y, (u, v) ∉ D → 0 < f v u → 0 < r u v
        have step_48 : (2, 1) ∉ figEdges ∧ 0 < resCap figEdges figCap figFlow 2 1
        let residualEdges : Set (Y × Y) := {p | 0 < r p.1 p.2}
        have step_49 : ∀ u v : Y, 0 < f u v → f u v < k u v → (u, v) ∈ residualEdges ∧ (v, u) ∈ residualEdges
        let figResidual : Fin 6 → Fin 6 → ℝ := resCap figEdges figCap figFlow
        have step_50 : figResidual = ![![0, 10, 10, 0, 0, 0], ![10, 0, 0, 5, 0, 0], ![0, 10, 0, 0, 0, 0], ![0, 0, 15, 0, 5, 10], ![0, 0, 10, 5, 0, 15], ![0, 0, 0, 5, 5, 0]]
        have step_51 : resReach r a b ∨ ¬ resReach r a b
        claim canImprove : resReach r a b → ¬ maximumFlow a b k f :=
          intro hroute
          choose ⟨p, hp⟩ : ∃ p : List Y, augmenting r a b p
          choose ⟨F, hF⟩ : ∃ F : ℝ, bottleneck r p F
          have step_52 : (∀ e ∈ pathEdges p, 0 < r e.1 e.2) ∧ 0 < F
          let g : Y → Y → ℝ := pushPath D f p F
          have step_53 : (∀ v : Y, v ≠ a → v ≠ b → netOut g v = netOut f v) ∧ conserves a b g
          let figPath : List (Fin 6) := [0, 2, 1, 3, 4, 5]
          have step_54 : augmenting figResidual 0 5 figPath ∧ bottleneck figResidual figPath 5 ∧ pushPath figEdges figFlow figPath 5 = ![![0, 10, 5, 0, 0, 0], ![0, 0, 5, 5, 0, 0], ![0, 0, 0, 0, 10, 0], ![0, 0, 0, 0, 0, 5], ![0, 0, 0, 0, 0, 10], ![0, 0, 0, 0, 0, 0]]
          claim updatedFeasible : isFeasible a b k g :=
            claim edgeBounds : ∀ u v : Y, (u, v) ∈ D → 0 ≤ g u v ∧ g u v ≤ k u v :=
              intro u v huv
              have step_55 : (u, v) ∈ pathEdges p ∨ (v, u) ∈ pathEdges p ∨ ((u, v) ∉ pathEdges p ∧ (v, u) ∉ pathEdges p)
              claim forward : (u, v) ∈ pathEdges p → 0 ≤ g u v ∧ g u v ≤ k u v :=
                intro hforward
                have step_56 : g u v = f u v + F ∧ f u v + F > f u v ∧ f u v ≥ 0
                have step_57 : g u v = f u v + F ∧ f u v + F ≤ f u v + r u v ∧ f u v + r u v = f u v + k u v - f u v ∧ f u v + k u v - f u v = k u v
                conclude
              claim backward : (v, u) ∈ pathEdges p → 0 ≤ g u v ∧ g u v ≤ k u v :=
                intro hbackward
                have step_58 : g u v = f u v - F ∧ f u v - F < f u v ∧ f u v ≤ k u v
                have step_59 : g u v = f u v - F ∧ f u v - F ≥ f u v - r v u ∧ f u v - r v u = f u v - f u v ∧ f u v - f u v = 0
                conclude
              have step_60 : (u, v) ∉ pathEdges p → (v, u) ∉ pathEdges p → g u v = f u v ∧ 0 ≤ g u v ∧ g u v ≤ k u v
              conclude
            have step_61 : isFeasible a b k f
            conclude
          have step_62 : isFeasible a b k g
          have step_63 : (∃! v : Y, (a, v) ∈ pathEdges p) ∧ (∀ u : Y, (u, a) ∉ pathEdges p) ∧ sourceValue a g = sourceValue a f + F ∧ sourceValue a f + F > sourceValue a f
          have step_64 : isFeasible a b k g ∧ sourceValue a f < sourceValue a g
          have step_65 : ¬ maximumFlow a b k f
          conclude
        have step_66 : ({u : Y → Y → ℝ | isFeasible a b k u} : Set (Y → Y → ℝ)).Nonempty ∧ IsCompact {u : Y → Y → ℝ | isFeasible a b k u} ∧ Continuous (sourceValue a) ∧ ∃ u : Y → Y → ℝ, maximumFlow a b k u
        have step_67 : maximumFlow a b k f → ¬ resReach r a b
        claim blocked : ¬ resReach r a b → ∃ S T : Finset Y, maximumFlow a b k f ∧ minimumCut a b k S T ∧ sourceValue a f = acrossCut k S T :=
          intro hblocked
          choose ⟨S, hS⟩ : ∃ S : Finset Y, ∀ v : Y, v ∈ S ↔ resReach r a v
          let T : Finset Y := Sᶜ
          have step_68 : separatingCut a b S T
          have step_69 : resReach r a a ∧ a ∈ S ∧ ¬ resReach r a b ∧ b ∈ T
          have step_70 : ∀ u ∈ S, ∀ v ∈ T, r u v = (k u v - f u v) + f v u ∧ (k u v - f u v) + f v u = 0
          have step_71 : ∀ u ∈ S, ∀ v ∈ T, 0 < r u v → resReach r a v ∧ v ∈ S ∧ False
          have step_72 : ∀ u ∈ S, ∀ v ∈ T, 0 ≤ k u v - f u v ∧ 0 ≤ f v u ∧ k u v - f u v = 0 ∧ f v u = 0
          have step_73 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y = 0 → x = 0 ∧ y = 0
          have step_74 : (∀ u ∈ S, ∀ v ∈ T, f u v = k u v) ∧ ∀ v ∈ T, ∀ u ∈ S, f v u = 0
          have step_75 : sourceValue a f = acrossCut k S T ∧ maximumFlow a b k f ∧ minimumCut a b k S T
          conclude
        conclude
      conclude
    conclude
