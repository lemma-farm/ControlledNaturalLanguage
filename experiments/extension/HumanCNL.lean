import HumanProof

/-!
Optional productions for the controlled-language experiments.
Activate with `open scoped HumanCNL`. Each expansion is a Lean proof step.
Neither source strings nor the corpus database are consulted at elaboration.
-/
open Lean
namespace HumanCNL

/- Introduce the binder already present in the goal. The guard, when
   supplied, is checked against the next input of the goal. -/
scoped macro "forEach " "(" x:ident " : " ty:term ")" : tactic =>
  `(tactic| intro ($x : $ty))

scoped macro "forEach " "(" x:ident " : " ty:term ")" " withGuard " h:ident " : " p:term : tactic =>
  `(tactic| intro ($x : $ty) ($h : ($p : Prop)))

scoped macro "supposing " h:ident " : " p:term : tactic =>
  `(tactic| intro ($h : ($p : Prop)))

/- A target declaration checks definitional equality, leaving the goal open. -/
scoped macro "weShow " p:term : tactic =>
  `(tactic| change ($p : Prop))

scoped macro "weDefine " x:ident " : " ty:term " := " v:term : tactic =>
  `(tactic| let $x : $ty := $v)

scoped macro "weDefine " f:ident " (" x:ident " : " dom:term ")" " : " cod:term " := " v:term : tactic =>
  `(tactic| let $f ($x : $dom) : $cod := $v)

/- The proof is mandatory. In particular a named premise cannot be
   introduced merely because its name is mentioned in a reason. -/
scoped macro "weHave " h:ident " : " p:term " because " proof:term : tactic =>
  `(tactic| have $h : ($p : Prop) := $proof)

scoped macro "weApply " rule:term : tactic =>
  `(tactic| apply $rule)

scoped macro "takeWitness " v:term : tactic =>
  `(tactic| refine Exists.intro $v ?_)

scoped macro "distinguish " h:ident " : " p:term : tactic =>
  `(tactic| by_cases $h : ($p : Prop))

/- Both reasons are checked before either local name becomes available. -/
scoped macro "respectively " "(" a:ident " : " p:term ")" " (" b:ident " : " q:term ")"
    " because " "[" u:term ", " v:term "]" : tactic =>
  `(tactic| obtain ⟨$a, $b⟩ : ($p : Prop) ∧ ($q : Prop) := And.intro $u $v)

/- A right-nested conjunction ending in True preserves each supplied proof
   as a whole, including a proof whose own conclusion is a conjunction.
   The final True has no left projection, so overshooting fails. -/
scoped macro "recordLinks " h:ident " := " "[" ps:term,+ "]" : tactic => do
  let mut chain ← `(True.intro)
  for proof in ps.getElems.reverse do
    chain ← `(And.intro $proof $chain)
  `(tactic| have $h := $chain)

/- Numerals are one-based. The limit bounds macro expansion on accidental
   large inputs. The requested proposition is checked independently. -/
scoped macro "citeLink " n:num " of " h:ident " as " aliasName:ident " : " p:term : tactic => do
  let k := n.getNat
  if k == 0 || k > 256 then
    Macro.throwErrorAt n "link number must be between 1 and 256"
  let mut tail ← `(($h : _))
  for _ in [1:k] do
    tail ← `(And.right $tail)
  `(tactic| have $aliasName : ($p : Prop) := And.left $tail)

end HumanCNL
