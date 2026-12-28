import HumanProof
import HumanCNL
import ProseHint

/-!
Run a theorem body on a disposable metavariable. No declaration or recovery
term is inserted. Use alongside, never instead of, the ordinary Lean run.
-/
open Lean Meta Elab Term Tactic Command
open Lean.Parser.Term Lean.Parser.Tactic

namespace Prospective

private def span (file : FileMap) (stx : Syntax) : Json :=
  let point (pos : Option String.Pos.Raw) : Json :=
    match pos with
    | none => .null
    | some p =>
      let q := file.toPosition p
      Json.mkObj [("line", toJson q.line), ("column", toJson q.column)]
  Json.mkObj [("start", point stx.getPos?), ("end", point stx.getTailPos?)]

/-- The locally accumulated trees have not yet received the surrounding
    command context. Walk their nodes directly without requiring that context. -/
private partial def collectOrigins (g : MVarId) (tree : InfoTree) : Array Syntax := Id.run do
  match tree with
  | .context _ inner => return collectOrigins g inner
  | .hole _ => return #[]
  | .node info children =>
    let mut hits := #[]
    if let .ofTacticInfo ti := info then
      if ti.mctxAfter.decls.contains g && !(ti.mctxBefore.decls.contains g) then
        hits := hits.push ti.stx
    for child in children do
      hits := hits ++ collectOrigins g child
    return hits

private def introduction? (trees : PersistentArray InfoTree) (g : MVarId) : Option Syntax := Id.run do
  let mut best : Option Syntax := none
  let mut width := 0
  for tree in trees do
    for hit in collectOrigins g tree do
      if let some start := hit.getPos? then
        if let some stop := hit.getTailPos? then
          let w := stop.byteIdx - start.byteIdx
          if best.isNone || w < width then
            best := some hit
            width := w
  return best

private def describe (g : MVarId) (file : FileMap) (fallback : Syntax)
    (trees : PersistentArray InfoTree) : MetaM Json := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasSorry || ty.hasExprMVar then
    throwError "A gap must have a fully determined target without placeholders"
  let mut ctx := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t ← instantiateMVars decl.type
    let val ← match decl.value? with
      | none => pure Json.null
      | some v => do
        let v ← instantiateMVars v
        if v.hasSorry then throwError "A local definition contains an admission"
        pure <| toJson (← ppExpr v).pretty
    if t.hasSorry || t.hasExprMVar then
      throwError "A local type is not fully determined"
    ctx := ctx.push <| Json.mkObj [("name", toJson decl.userName.toString),
      ("type", toJson (← ppExpr t).pretty), ("value", val)]
  let src := introduction? trees g
  return Json.mkObj [("tag", toJson (← g.getTag).toString),
    ("context", .arr ctx), ("target", toJson (← ppExpr ty).pretty),
    ("display", toJson (← ppGoal g).pretty),
    ("origin", toJson (if src.isSome then "tactic" else "body")),
    ("range", span file (src.getD fallback))]

elab "#record " id:ident bs:bracketedBinder* " : " target:term " := " "by " body:tacticSeq : command => do
  let file ← getFileMap
  let result ← liftTermElabM <| Term.withoutErrToSorry <| Term.withoutAutoBoundImplicit do
    Term.elabBinders bs fun _ => do
      let prop ← Term.elabTermEnsuringType target (mkSort .zero)
      Term.synthesizeSyntheticMVarsNoPostponing
      let prop ← instantiateMVars prop
      if prop.hasExprMVar || prop.hasSorry then throwErrorAt target "Incomplete theorem target"
      let root ← mkFreshExprSyntheticOpaqueMVar prop
      let pending ← Tactic.run root.mvarId! <| Tactic.withoutRecover <| evalTactic body
      Term.synthesizeSyntheticMVarsNoPostponing
      let proof ← instantiateMVars root
      if proof.hasSorry then throwErrorAt body "The attempted proof contains an admission"
      let trees ← getInfoTrees
      let mut gaps := #[]
      for goal in pending do
        unless ← goal.isAssigned do
          gaps := gaps.push (← describe goal file body trees)
      return Json.mkObj [("name", toJson id.getId.toString), ("body", span file body),
        ("proposition", toJson (← ppExpr prop).pretty), ("goals", .arr gaps)]
  logInfoAt id m!"PROSPECTIVE_GAPS {result.compress}"

end Prospective
