import GapCheck
import HumanProof
import Mathlib
import ProseHint
open scoped HumanProof
set_option humanProof.auto false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section
open Set Function Classical
def leafSet {D : Type} (T : D → Option (D × D)) : Set D := {x | T x = none}
def branchSet {D : Type} (T : D → Option (D × D)) : Set D := {x | (T x).isSome = true}
def leftTree {D : Type} (T : D → Option (D × D)) (x : ↥(branchSet T)) : D := ((T x.val).get x.property).1
def rightTree {D : Type} (T : D → Option (D × D)) (x : ↥(branchSet T)) : D := ((T x.val).get x.property).2
def takeBranch {D : Type} (T : D → Option (D × D)) (x : D) (f : Bool) : Option D := (T x).map (fun c => if f then c.2 else c.1)
def walkTree {D : Type} (T : D → Option (D × D)) (x : D) (p : List Bool) : Option D := p.foldr (fun f y => y.bind (fun z => takeBranch T z f)) (some x)
def treesBelow {D : Type} (T : D → Option (D × D)) (x : D) : Set D := {z | ∃ p : List Bool, walkTree T x p = some z}
def properBelow {D : Type} (T : D → Option (D × D)) (x : D) : Set D := {z | ∃ p : List Bool, p ≠ [] ∧ walkTree T x p = some z}
def finiteSuffix (f : ℕ → Bool) (n : ℕ) : List Bool := (List.range (n+1)).reverse.map f
def isRoute {D : Type} (T : D → Option (D × D)) (x : D) (f : ℕ → Bool) : Prop := ∀ n : ℕ, ∃ z ∈ branchSet T, walkTree T x (finiteSuffix f n) = some z
def longRoute {D : Type} (T : D → Option (D × D)) (x : D) : Prop := ∃ f : ℕ → Bool, isRoute T x f
def sharedBelow {D : Type} (T : D → Option (D × D)) (x : D) : Prop := ∃ (p q : List Bool) (y : D), p ≠ q ∧ walkTree T x p = some y ∧ walkTree T x q = some y
def finTree {D : Type} (T : D → Option (D × D)) : Set D := {x | ¬ longRoute T x ∧ ¬ sharedBelow T x}
def treeClosed {D : Type} (T : D → Option (D × D)) (C : Set D) : Prop := leafSet T ⊆ C ∧ ∀ x l r, T x = some (l,r) → l ∈ C → r ∈ C → Disjoint (treesBelow T l) (treesBelow T r) → x ∈ C
def recTree {D : Type} (T : D → Option (D × D)) : Set D := {x | ∀ C : Set D, treeClosed T C → x ∈ C}
def treeSize {D : Type} (T : D → Option (D × D)) (x : D) : ℕ∞ := (treesBelow T x).encard
def preferLeft {D : Type} (T : D → Option (D × D)) (x : D) : Bool := if ∃ y, takeBranch T x false = some y ∧ y ∉ recTree T then false else true
def descendTree {D : Type} (T : D → Option (D × D)) (x : D) : D := (takeBranch T x (preferLeft T x)).getD x
def searchDiagram : ℝ → Option (ℝ × ℝ) := fun x => if x = 6.8 then some (Real.pi, 8) else if x = Real.pi then some (3, 4.9) else if x = 8 then some (7, 9) else if x = 3 then some (0.5, 3.1) else if x = 4.9 then some (3.7, 5) else if x = 0.5 then some (0.4, 0.6) else if x = 3.7 then some (3.2, 4) else none
def searchOrdered (B : ℝ → Option (ℝ × ℝ)) (x : ℝ) : Prop := ∀ z ∈ treesBelow B x, ∀ l r, B z = some (l,r) → (∀ y ∈ treesBelow B l, y < z) ∧ (∀ y ∈ treesBelow B r, z < y)
def skewDiagram (n : ℕ) (u : ℕ × Bool) : Option ((ℕ × Bool) × (ℕ × Bool)) := if u.2 = false ∧ u.1 < n then some ((u.1,true),(u.1+1,false)) else none
def skewLabel (u : ℕ × Bool) : ℝ := (u.1 : ℝ) + (if u.2 then 1/2 else 0)
def heapTree (n : ℕ) : Option (ℕ × ℕ) := some (2*n+1, 2*n+2)
def loopTree (_x : Unit) : Option (Unit × Unit) := some ((),())
def twinTree (x : Bool) : Option (Bool × Bool) := if x then some (false,false) else none
#record reading (D : Type) (T : D → Option (D × D)) : finTree T = recTree T := by
  declarative
    Hint "7.6.1 Binary Branching"
    have step_1 : ∀ x : D, T x = none ∨ ∃ l r, T x = some (l,r)
    Hint "Allowing more than two branches is important in some applications, but binary branching is most common and is enough to illustrate all the important ideas."
    Hint "There are lots of ways to represent trees as a computer data structure—or a mathematical set—but we will take an abstract approach that will enable us, largely, to understand binary trees without worrying about how they are represented."
    Hint "A crucial property of a binary branching tree is whether or not it is a leaf."
    have step_2 : ∀ x : D, Nonempty (Decidable (T x = none))
    let isLeaf : D → Prop := fun x => T x = none
    have step_3 : ∀ x : D, x ∈ leafSet T ↔ isLeaf x
    have step_4 : leafSet T = {x | isLeaf x}
    have step_5 : ∀ x : D, x ∉ leafSet T → ∃ l r, T x = some (l,r)
    have step_6 : ∀ x : ↥(branchSet T), T x.val = some (leftTree T x, rightTree T x)
    have step_7 : branchSet T = Set.univ \ leafSet T
    let left : ↥(branchSet T) → D := leftTree T
    let right : ↥(branchSet T) → D := rightTree T
    have step_8 : ∀ x : ↥(branchSet T), takeBranch T x.val false = some (left x) ∧ takeBranch T x.val true = some (right x)
    Hint "Subtrees"
    have step_9 : ∀ (B : ℝ → Option (ℝ × ℝ)) (x : ℝ), searchOrdered B x → ∀ y ∈ treesBelow B x, searchOrdered B y
    let selectors : Type := List Bool
    have step_10 : searchOrdered searchDiagram 6.8 ∧ (treesBelow searchDiagram 6.8).ncard = 15
    let demo : List Bool := [true,false,false]
    have step_11 : demo.length = 3 ∧ (walkTree searchDiagram 6.8 demo).isSome = true
    have step_12 : takeBranch searchDiagram 6.8 false = some Real.pi
    have step_13 : takeBranch searchDiagram Real.pi false = some 3 ∧ takeBranch searchDiagram 3 true = some 3.1
    have step_14 : ((takeBranch searchDiagram 6.8 false).bind (fun x => takeBranch searchDiagram x false)).bind (fun x => takeBranch searchDiagram x true) = some 3.1
    have step_15 : ∀ (x y : D) (p : List Bool) (f : Bool), takeBranch T x f = some y → walkTree T x (p ++ [f]) = walkTree T y p
    have step_16 : ∀ (x : D) (p : List Bool), walkTree T x p = p.foldr (fun f y => y.bind (fun z => takeBranch T z f)) (some x)
    have step_17 : walkTree searchDiagram 6.8 demo = some 3.1
    have step_18 : ∀ (x y : D) (p q : List Bool), walkTree T x p = some y → y ∈ leafSet T → q ≠ [] → walkTree T x (q ++ p) = none
    have step_19 : walkTree searchDiagram 6.8 [true,true] = some 9 ∧ 9 ∈ leafSet searchDiagram ∧ walkTree searchDiagram 6.8 [false,true,true] = none
    have step_20 : ∀ x ∈ leafSet T, takeBranch T x false = none ∧ takeBranch T x true = none
    Hint "There’s a technicality worth noting here that can be confusing."
    Hint "When people talk about trees they normally mean the whole tree structure of the kind shown in Figures 7.1 and 7.2 above."
    have step_21 : ∀ n : ℕ, (∀ i : ℕ, i < n → skewDiagram n (i,false) = some ((i,true),(i+1,false)) ∧ skewDiagram n (i,true) = none ∧ skewLabel (i,true) = (i : ℝ) + 1/2) ∧ walkTree (skewDiagram n) (0,false) (List.replicate n true) = some (n,false) ∧ skewDiagram n (n,false) = none
    Hint "In this section, that’s not what “tree” means."
    have step_22 : ∀ x : D, walkTree T x [] = some x
    have step_23 : ∀ (x y : D) (p : List Bool), walkTree T x p = some y → y ∈ treesBelow T x
    have step_24 : ∀ x : D, ∀ p : List Bool, ∀ f : Bool, walkTree T x (f::p) = (walkTree T x p).bind (fun z => takeBranch T z f)
    have step_25 : ∀ (f : Bool) (p : List Bool), [f] ++ p = f::p
    have step_26 : (true :: demo) = [true,true,false,false]
    have step_27 : demo ++ [true] = [true,false,false,true] ∧ (demo ++ [true]).length = 4
    have step_28 : ∀ (x : D) (p : List Bool), walkTree T x p = none ∨ ∃ z : D, walkTree T x p = some z
    have step_29 : ∀ x : D, walkTree T x [] = some x
    have step_30 : ∀ x : D, ([] : List Bool).length = 0 ∧ walkTree T x [] = some x
    have step_31 : ∀ (x y : D) (f : Bool) (p : List Bool), walkTree T x p = some y → y ∈ branchSet T → walkTree T x (f::p) = takeBranch T y f
    have step_32 : ∀ (x : D) (f : Bool) (p : List Bool), (walkTree T x p = none ∨ ∃ y ∈ leafSet T, walkTree T x p = some y) → walkTree T x (f::p) = none
    have step_33 : ∀ x : D, treesBelow T x = Set.range (fun p : {q : List Bool // (walkTree T x q).isSome = true} => (walkTree T x p.val).get p.property)
    Hint "More precisely,"
    have step_34 : ∀ x : D, treesBelow T x = {y | ∃ p : List Bool, walkTree T x p = some y}
    Hint "⁶ An alternative Constructor case could have been"
    have step_35 : ∀ (x : ↥(branchSet T)) (p : List Bool) (f : Bool), walkTree T x.val (p ++ [f]) = walkTree T (if f then right x else left x) p
    have step_36 : ∀ x : D, properBelow T x = {y | ∃ p : List Bool, p ≠ [] ∧ walkTree T x p = some y}
    have step_37 : ∀ x : D, treesBelow T x = properBelow T x ∪ {x}
    have step_38 : ∀ (x : D) (p : List Bool), p ≠ [] → walkTree T x p = some x → x ∈ properBelow T x ∩ ({x} : Set D)
    Hint "There are a couple of obvious facts about paths and subtrees that we might just take for granted but are worth saying explicitly."
    have step_39 : ∀ x l r, T x = some (l,r) → ∀ y ∈ properBelow T x, y ∈ treesBelow T l ∨ y ∈ treesBelow T r
    have step_40 : ∀ x ∈ leafSet T, properBelow T x = ∅
    have step_41 : ∀ x l r, T x = some (l,r) → properBelow T x = treesBelow T l ∪ treesBelow T r
    have step_42 : ∀ x l r, T x = some (l,r) → treesBelow T x = {x} ∪ treesBelow T l ∪ treesBelow T r
    have step_43 : ∀ x y z f p, takeBranch T x f = some y → walkTree T x (p ++ [f]) = some z → z ∈ treesBelow T y
    have step_44 : ∀ x : D, ∀ y ∈ treesBelow T x, treesBelow T y ⊆ treesBelow T x
    have step_45 : ∀ x : D, ∀ y ∈ properBelow T x, treesBelow T y ⊆ properBelow T x
    have step_46 : ∀ x y z p q, walkTree T x p = some y → walkTree T y q = some z → walkTree T x (q ++ p) = some z
    have step_47 : ∀ p q : List Bool, 0 < p.length → 0 < (q ++ p).length
    Hint "7.6.2 Binary Trees"
    Hint "Although we’ve called the elements of $\\mathrm{BBTr}$ binary branching “trees,” the abstract way we defined $\\mathrm{BBTr}$ allows some weird stuff to happen."
    have step_48 : () ∈ properBelow loopTree ()
    have step_49 : (∀ n : ℕ, n ∉ properBelow heapTree n) ∧ (treesBelow heapTree 0).Infinite
    have step_50 : ∀ n : ℕ, takeBranch heapTree n false = some (2*n+1) ∧ takeBranch heapTree n true = some (2*n+2)
    have step_51 : treesBelow heapTree 0 = Set.univ ∧ (treesBelow heapTree 0).Infinite
    have step_52 : ∀ (x : D) (p q : List Bool), walkTree T x (q ++ p) = (walkTree T x p).bind (fun y => walkTree T y q)
    have step_53 : ∀ x y z p q, p ≠ [] → q ≠ [] → walkTree T x p = some y → walkTree T y q = some z → y ∈ properBelow T x ∧ z ∈ properBelow T y ∧ z ∈ properBelow T x
    have step_54 : leafSet heapTree = ∅ ∧ isRoute heapTree 0 (fun _ => false)
    have step_55 : ∀ x : D, (x ∈ properBelow T x ∨ (treesBelow T x).Infinite) → longRoute T x
    have step_56 : ∀ x : D, ¬ longRoute T x → x ∉ properBelow T x ∧ (treesBelow T x).Finite ∧ ∀ f : ℕ → Bool, ∃ n : ℕ, ¬ ∃ y ∈ branchSet T, walkTree T x (finiteSuffix f n) = some y
    have step_57 : ∀ (f : ℕ → Bool) (n : ℕ), (finiteSuffix f n).length = n+1
    have step_58 : ∀ (x : D) (f : ℕ → Bool), isRoute T x f ↔ ∀ n : ℕ, ∃ y ∈ branchSet T, walkTree T x (finiteSuffix f n) = some y
    Hint "But there’s still a problem."
    have step_59 : ¬ longRoute twinTree true ∧ sharedBelow twinTree true
    have step_60 : takeBranch twinTree true false = some false ∧ takeBranch twinTree true true = some false
    have step_61 : ∀ x : D, sharedBelow T x ↔ ∃ (p q : List Bool) (y : D), p ≠ q ∧ walkTree T x p = some y ∧ walkTree T x q = some y
    have step_62 : (∀ p : List Bool, (walkTree searchDiagram 7 p).isSome = (walkTree searchDiagram 9 p).isSome) ∧ (7 : ℝ) ≠ 9 ∧ ¬ sharedBelow searchDiagram 8
    Hint "Sharing of subtrees can be very useful in getting a compact representation of a tree, but it seriously complicates adding or removing values from search trees, so we will forbid sharing as well."
    have step_63 : ∀ x ∈ finTree T, ¬ sharedBelow T x
    have step_64 : finTree T = {x | ¬ longRoute T x ∧ ¬ sharedBelow T x}
    Hint "There is also a simple way to define trees recursively."
    have step_65 : treeClosed T (recTree T) ∧ ∀ C : Set D, treeClosed T C → recTree T ⊆ C
    have step_66 : leafSet T ⊆ recTree T
    have step_67 : ∀ x l r, T x = some (l,r) → l ∈ recTree T → r ∈ recTree T → treesBelow T l ∩ treesBelow T r = ∅ → x ∈ recTree T
    have step_68 : (∀ x ∈ recTree T, (treesBelow T x).Finite) ↔ ∀ x ∈ recTree T, treeSize T x < ⊤
    have step_69 : ∀ x : D, treeSize T x = (treesBelow T x).encard
    claim finiteRec : ∀ x ∈ recTree T, treeSize T x < ⊤ :=
      have step_70 : treeClosed T {x | treeSize T x < ⊤} → ∀ x ∈ recTree T, treeSize T x < ⊤
      have step_71 : ∀ x ∈ leafSet T, treesBelow T x = {x} ∧ treeSize T x = 1 ∧ treeSize T x < ⊤
      claim finiteJoin : ∀ x l r, T x = some (l,r) → treeSize T l < ⊤ → treeSize T r < ⊤ → treeSize T x < ⊤ :=
        intro x l r hx hl hr
        have step_72 : treeSize T x ≤ 1 + treeSize T l + treeSize T r ∧ 1 + treeSize T l + treeSize T r < ⊤
        conclude
      conclude
    have step_73 : ∀ x l r, T x = some (l,r) → (({x} : Set D) ∪ treesBelow T l ∪ treesBelow T r).encard ≤ 1 + (treesBelow T l).encard + (treesBelow T r).encard
    have step_74 : ∀ x : D, (¬ longRoute T x ∧ ¬ sharedBelow T x) ↔ x ∈ recTree T
    Hint "It takes a bit of ingenuity to prove this."
    claim recursiveSound : recTree T ⊆ finTree T :=
      have step_75 : treeClosed T (recTree T ∩ finTree T) → recTree T ⊆ finTree T
      have step_76 : ∀ x ∈ leafSet T, properBelow T x = ∅ ∧ ¬ longRoute T x ∧ ¬ sharedBelow T x
      claim joinSound : ∀ x l r, T x = some (l,r) → l ∈ recTree T → r ∈ recTree T → Disjoint (treesBelow T l) (treesBelow T r) → l ∈ finTree T → r ∈ finTree T → x ∈ finTree T :=
        intro x l r hx hl hr hd
        intro ihl ihr
        have step_77 : (¬ longRoute T l ∧ ¬ sharedBelow T l) ∧ (¬ longRoute T r ∧ ¬ sharedBelow T r)
        have step_78 : treeSize T x = 1 + treeSize T l + treeSize T r
        have step_79 : ∀ f : ℕ → Bool, isRoute T x f → isRoute T (if f 0 then r else l) (fun n => f (n+1))
        have step_80 : ∀ (f : ℕ → Bool) (n : ℕ), finiteSuffix f (n+1) = finiteSuffix (fun i => f (i+1)) n ++ [f 0]
        have step_81 : ¬ longRoute T x
        claim noSharing : ¬ sharedBelow T x :=
          have step_82 : x ∉ treesBelow T l ∧ x ∉ treesBelow T r ∧ x ∉ properBelow T x
          have step_83 : (∃ p : List Bool, p ≠ [] ∧ walkTree T x p = some x) → longRoute T x
          have step_84 : sharedBelow T x → ¬ Disjoint (treesBelow T l) (treesBelow T r)
          conclude
        conclude
      conclude
    have step_85 : ∀ x y f p q z, takeBranch T x f = some y → p ++ [f] ≠ q ++ [f] → walkTree T x (p ++ [f]) = some z → walkTree T x (q ++ [f]) = some z → p ≠ q ∧ walkTree T y p = some z ∧ walkTree T y q = some z
    claim recursiveComplete : finTree T ⊆ recTree T :=
      claim contrapositive : ∀ x : D, x ∉ recTree T → longRoute T x ∨ sharedBelow T x :=
        intro x hn
        have step_86 : x ∉ leafSet T
        choose ⟨l, r, hx⟩ : ∃ l r, T x = some (l,r)
        have step_87 : ¬ Disjoint (treesBelow T l) (treesBelow T r) → sharedBelow T x
        have step_88 : ∀ p q : List Bool, ∀ y : D, walkTree T l p = some y → walkTree T r q = some y → p ++ [false] ≠ q ++ [true] ∧ walkTree T x (p ++ [false]) = some y ∧ walkTree T x (q ++ [true]) = some y
        claim separated : Disjoint (treesBelow T l) (treesBelow T r) → longRoute T x ∨ sharedBelow T x :=
          intro hd
          have step_89 : l ∈ recTree T → r ∈ recTree T → x ∈ recTree T
          have step_90 : ¬ (l ∈ recTree T ∧ r ∈ recTree T)
          choose ⟨f₀, y, hy⟩ : ∃ (f₀ : Bool) (y : D), takeBranch T x f₀ = some y ∧ y ∉ recTree T
          have step_91 : ∀ a b, T y = some (a,b) → ¬ Disjoint (treesBelow T a) (treesBelow T b) → sharedBelow T x
          have step_92 : ∀ (p q : List Bool) (z : D), p ≠ q → walkTree T y p = some z → walkTree T y q = some z → p ++ [f₀] ≠ q ++ [f₀] ∧ walkTree T x (p ++ [f₀]) = some z ∧ walkTree T x (q ++ [f₀]) = some z
          claim noSharedRoute : ¬ sharedBelow T x → longRoute T x :=
            intro hns
            have step_93 : ∀ a b, T y = some (a,b) → ¬ (a ∈ recTree T ∧ b ∈ recTree T)
            choose ⟨f₁, z, hz⟩ : ∃ (f₁ : Bool) (z : D), takeBranch T y f₁ = some z ∧ z ∉ recTree T
            have step_94 : ¬ sharedBelow T z → ¬ longRoute T z → ∃ (f₂ : Bool) (u : D), takeBranch T z f₂ = some u ∧ u ∉ recTree T
            have step_95 : ∀ w : D, w ∉ recTree T → ¬ sharedBelow T w → (∃ v, takeBranch T w (preferLeft T w) = some v ∧ v ∉ recTree T) ∧ ((∃ v, takeBranch T w false = some v ∧ v ∉ recTree T) → preferLeft T w = false)
            let f : ℕ → Bool := fun n => if n = 0 then f₀ else if n = 1 then f₁ else preferLeft T ((descendTree T)^[n-2] z)
            have step_96 : isRoute T x f
            conclude
          conclude
        conclude
      conclude
    have step_97 : ∀ x : D, x ∉ recTree T → ¬ sharedBelow T x → ∀ n : ℕ, (descendTree T)^[n] x ∉ recTree T ∧ (descendTree T)^[n] x ∈ branchSet T
    conclude
