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
private partial def collectTactics (tree : InfoTree) (acc : Array TacticInfo) : Array TacticInfo := Id.run do
  match tree with
  | .context _ inner => return collectTactics inner acc
  | .hole _ => return acc
  | .node info children =>
    let mut result := acc
    if let .ofTacticInfo ti := info then
      result := result.push ti
    for child in children do
      result := collectTactics child result
    return result

private def introduction? (infos : Array TacticInfo) (g : MVarId) : Option Syntax := Id.run do
  let mut best : Option Syntax := none
  let mut width := 0
  for ti in infos do
    if ti.mctxAfter.decls.contains g && !(ti.mctxBefore.decls.contains g) then
      let hit := ti.stx
      if let some start := hit.getPos? then
        if let some stop := hit.getTailPos? then
          let w := stop.byteIdx - start.byteIdx
          if best.isNone || w < width then
            best := some hit
            width := w
  return best

/- Only reuse a one-line non-let declaration when its free-variable id and
   instantiated type agree and the current, independently printed goal
   contains that exact name and type as a whole ungrouped context line. -/
private structure Cached where
  ty : Expr
  name : Name
  line : String
  entry : Json

private abbrev Cache := Std.HashMap FVarId Cached

private def describe (g : MVarId) (file : FileMap) (fallback : Syntax)
    (infos : Array TacticInfo) (cache : Cache) : MetaM (Json × Cache) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  if ty.hasSorry || ty.hasExprMVar then
    throwError "A gap must have a fully determined target without placeholders"
  let goalText := (← ppGoal g).pretty
  let goalLines : Std.HashSet String := Std.HashSet.ofList (goalText.splitOn "\n")
  let mut next := cache
  let mut ctx := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let t ← instantiateMVars decl.type
    if let some old := cache[decl.fvarId]? then
      if decl.value?.isNone && old.name == decl.userName && old.ty == t && goalLines.contains old.line then
        ctx := ctx.push old.entry
        continue
    let val ← match decl.value? with
      | none => pure Json.null
      | some v => do
        let v ← instantiateMVars v
        if v.hasSorry then throwError "A local definition contains an admission"
        pure <| toJson (← ppExpr v).pretty
    if t.hasSorry || t.hasExprMVar then
      throwError "A local type is not fully determined"
    let printed := (← ppExpr t).pretty
    let entry := Json.mkObj [("name", toJson decl.userName.toString),
      ("type", toJson printed), ("value", val)]
    ctx := ctx.push entry
    if decl.value?.isNone then
      let line := decl.userName.toString ++ " : " ++ printed
      if goalLines.contains line then
        next := next.insert decl.fvarId ⟨t,decl.userName,line,entry⟩
  let src := introduction? infos g
  let rng := span file (src.getD fallback)
  return (Json.mkObj [("tag", toJson (← g.getTag).toString),
    ("context", .arr ctx), ("target", toJson (← ppExpr ty).pretty),
    ("display", toJson goalText),
    ("origin", toJson (if src.isSome then "tactic" else "body")),
    ("range", rng)], next)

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
      let mut infos := #[]
      for tree in trees do
        infos := collectTactics tree infos
      let mut cache : Cache := {}
      let mut gaps := #[]
      for goal in pending do
        unless ← goal.isAssigned do
          let (entry, updated) ← describe goal file body infos cache
          cache := updated
          gaps := gaps.push entry
      return Json.mkObj [("name", toJson id.getId.toString), ("body", span file body),
        ("proposition", toJson (← ppExpr prop).pretty), ("goals", .arr gaps)]
  logInfoAt id m!"PROSPECTIVE_GAPS {result.compress}"

end Prospective
