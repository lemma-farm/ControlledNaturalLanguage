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
def gameStart (n : ℕ) : List ℕ × List (ℕ × ℕ) := ([n], [])
def splitStep (s t : List ℕ × List (ℕ × ℕ)) : Prop := ∃ (a b : ℕ) (rest : List ℕ), 0 < a ∧ 0 < b ∧ s.1.Perm ((a+b)::rest) ∧ t.1.Perm (a::b::rest) ∧ t.2 = s.2 ++ [(a,b)]
def playFrom (n : ℕ) (s : List ℕ × List (ℕ × ℕ)) : Prop := Relation.ReflTransGen splitStep (gameStart n) s
def fullPlay (n : ℕ) (w : List (ℕ × ℕ)) : Prop := playFrom n (List.replicate n 1, w)
def moveScore (m : ℕ × ℕ) : ℕ := m.1 * m.2
def totalScore (w : List (ℕ × ℕ)) : ℕ := (w.map moveScore).sum
def optimalPlay (n : ℕ) (w : List (ℕ × ℕ)) : Prop := fullPlay n w ∧ ∀ v, fullPlay n v → totalScore v ≤ totalScore w
def scoreLaw (n : ℕ) : Prop := ∀ w, fullPlay n w → totalScore w = n*(n-1)/2
def throughSize (n : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ n → scoreLaw k
def interleaved (u v w : List (ℕ × ℕ)) : Prop := ∃ colors : List ((ℕ × ℕ) × Bool), colors.map Prod.fst = w ∧ (colors.filter (fun x => x.2)).map Prod.fst = u ∧ (colors.filter (fun x => !x.2)).map Prod.fst = v
def demoMoves : List (ℕ × ℕ) := [(5,5),(3,2),(4,1),(2,2),(2,1),(1,1),(1,1),(1,1),(1,1)]
def demoHeights : List (List ℕ) := [[10],[5,5],[5,3,2],[4,3,2,1],[2,3,2,1,2],[2,2,2,1,2,1],[1,2,2,1,2,1,1],[1,1,2,1,2,1,1,1],[1,1,1,1,2,1,1,1,1],[1,1,1,1,1,1,1,1,1,1]]
def demoIndices : List ℕ := [0,1,0,0,1,0,1,2,4]
def demoTrace : List (List ℕ × List (ℕ × ℕ)) := demoHeights.zip ((List.range 10).map (fun i => demoMoves.take i))
#record reading : ∀ n : ℕ, 1 ≤ n → ∀ w, fullPlay n w → totalScore w = n*(n-1)/2 := by
  declarative
    Hint "5.2.5 The Stacking Game"
    Hint "Here is another exciting game that’s surely about to sweep the nation!"
    have step_1 : ∀ n : ℕ, gameStart n = ([n], [])
    have step_2 : ∀ n s, playFrom n s ↔ Relation.ReflTransGen splitStep (gameStart n) s
    have step_3 : ∀ s t, splitStep s t ↔ ∃ (a b : ℕ) (rest : List ℕ), 0 < a ∧ 0 < b ∧ s.1.Perm ((a+b)::rest) ∧ t.1.Perm (a::b::rest) ∧ t.2 = s.2 ++ [(a,b)]
    have step_4 : ∀ n w, fullPlay n w ↔ playFrom n (List.replicate n 1, w)
    have step_5 : ∀ a b : ℕ, moveScore (a,b) = a*b
    have step_6 : ∀ w, totalScore w = (w.map moveScore).sum
    have step_7 : ∀ n w, optimalPlay n w ↔ fullPlay n w ∧ ∀ v, fullPlay n v → totalScore v ≤ totalScore w
    let initialHeight : ℕ := 10
    have step_8 : fullPlay initialHeight demoMoves
    Hint "Can you find a better strategy?"
    Hint "Analyzing the Game"
    have step_9 : ∀ P : ℕ → Prop, (∀ n : ℕ, (∀ k : ℕ, k < n → P k) → P n) → ∀ n : ℕ, P n
    have step_10 : ∀ n : ℕ, 1 ≤ n → ∀ u v, fullPlay n u → fullPlay n v → totalScore u = totalScore v
    Hint "There are a couple technical points to notice in the proof:"
    Hint "The template for a strong induction proof mirrors the one for ordinary induction."
    Hint "As with ordinary induction, we have some freedom to adjust indices."
    have step_11 : (scoreLaw 1 ∧ (∀ n : ℕ, 1 ≤ n → throughSize n → scoreLaw (n+1))) → ∀ n : ℕ, 1 ≤ n → scoreLaw n
    have step_12 : demoTrace.IsChain splitStep ∧ demoMoves.map moveScore = [25,6,4,4,2,1,1,1,1] ∧ totalScore demoMoves = 45
    have step_13 : demoTrace.head? = some (gameStart 10) ∧ demoTrace.getLast? = some (List.replicate 10 1, demoMoves)
    have step_14 : ∀ (i a b : ℕ), demoMoves[i]? = some (a,b) → ∃ (j : ℕ) (row nextRow : List ℕ), demoIndices[i]? = some j ∧ demoHeights[i]? = some row ∧ demoHeights[i+1]? = some nextRow ∧ row[j]? = some (a+b) ∧ nextRow = row.set j a ++ [b]
    have step_15 : ∀ P : ℕ → Prop, P 1 → (∀ n : ℕ, 1 ≤ n → (∀ k : ℕ, 1 ≤ k → k ≤ n → P k) → P (n+1)) → ∀ n : ℕ, 1 ≤ n → P n
    let P : ℕ → Prop := scoreLaw
    have step_16 : ∀ n : ℕ, P n ↔ ∀ w, fullPlay n w → totalScore w = n*(n-1)/2
    have step_17 : ∀ n : ℕ, P n → ∀ (a b : ℕ) t, fullPlay n ((a,b)::t) → totalScore ((a,b)::t) = n*(n-1)/2
    have step_18 : (gameStart 1).1 = [1] ∧ (gameStart 1).1.sum = 1
    have step_19 : (¬ ∃ t, splitStep (gameStart 1) t) ∧ ∀ w, fullPlay 1 w → w = [] ∧ totalScore w = 1*(1-1)/2 ∧ totalScore w = 0
    have step_20 : (∀ a b : ℕ, 0 < a → 0 < b → 2 ≤ a+b) ∧ ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a+b = 1
    have step_21 : P 1
    claim stepCase : ∀ n : ℕ, 1 ≤ n → throughSize n → P (n+1) :=
      intro n hn ih
      intro w hw
      have step_22 : (gameStart (n+1)).1 = [n+1]
      have step_23 : 2 ≤ n+1 ∧ w ≠ []
      choose ⟨a, b, t, hsplit⟩ : ∃ (a b : ℕ) (t : List (ℕ × ℕ)), w = (a,b)::t ∧ a+b = n+1 ∧ 0 < a ∧ 0 < b ∧ a ≤ n ∧ b ≤ n
      have step_24 : ∀ i j : ℕ, i+j = n+1 → 0 < i → 0 < j → i ≤ n ∧ j ≤ n
      have step_25 : ∃ u v, fullPlay a u ∧ fullPlay b v ∧ interleaved u v t
      have step_26 : moveScore (a,b) = a*b
      have step_27 : ∀ u v, fullPlay a u → interleaved u v t → totalScore u = a*(a-1)/2
      have step_28 : ∀ u v, fullPlay b v → interleaved u v t → totalScore v = b*(b-1)/2
      choose ⟨u, v, hgroups⟩ : ∃ u v, fullPlay a u ∧ fullPlay b v ∧ interleaved u v t
      have step_29 : totalScore t = totalScore u + totalScore v
      have step_30 : totalScore w = moveScore (a,b) + totalScore u + totalScore v
      have step_31 : P a ∧ P b
      have step_32 : totalScore w = a*b + a*(a-1)/2 + b*(b-1)/2
      have step_33 : totalScore w = ((a+b)^2-(a+b))/2 ∧ ((a+b)^2-(a+b))/2 = (a+b)*((a+b)-1)/2
      have step_34 : totalScore w = (n+1)*n/2
      have step_35 : a*b + a*(a-1)/2 + b*(b-1)/2 = (2*a*b + a^2-a + b^2-b)/2 ∧ 2*a*b + a^2-a + b^2-b = (a+b)^2-(a+b)
      have step_36 : a+b = n+1 → (a+b)*((a+b)-1)/2 = (n+1)*n/2
      conclude
    have step_37 : ∀ n : ℕ, 1 ≤ n → throughSize n → ∀ (a b : ℕ) t, fullPlay (n+1) ((a,b)::t) → totalScore ((a,b)::t) = (n+1)*n/2
    conclude
