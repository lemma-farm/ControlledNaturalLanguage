import Lean

/-!
Run Lean's frontend independently on files with identical import lines.
Only the immutable environment immediately after imports is reused.
No command state, local declarations, messages or elaborated files are shared.
-/
open Lean Elab

private def importLines (s : String) : Array String :=
  ((s.splitOn "\n").filter (·.startsWith "import ")).toArray

unsafe def main (args : List String) : IO UInt32 := do
  let first :: _ := args | throw <| IO.userError "Expected at least one input path"
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let opts : Options := ({} : Options).setBool `Elab.async false
  let initial ← IO.FS.readFile first
  let imports := importLines initial
  let ctx := Parser.mkInputContext initial first
  let (header, _, notes) ← Parser.parseHeader ctx
  let (pristine, imported) ← processHeader header opts notes ctx (mainModule := `ProspectiveInput)
  if imported.hasErrors then
    for m in imported.toList do IO.eprintln (← m.toJson).compress
    return 2
  let mut failed := false
  for path in args do
    let s ← IO.FS.readFile path
    if importLines s != imports then throw <| IO.userError "Mixed imports in batch"
    let input := Parser.mkInputContext s path
    let (_, parserState, messages) ← Parser.parseHeader input
    let fresh := Command.mkState pristine messages opts
    let state ← Lean.Elab.IO.processCommands input parserState fresh
    let messages := state.commandState.messages
    let out ← messages.toList.mapM fun m => m.toJson
    let result := Json.mkObj [("file", toJson path), ("errors", toJson messages.hasErrors),
      ("messages", toJson out)]
    IO.println ("PROSPECTIVE_FILE " ++ result.compress)
    (← IO.getStdout).flush
    failed := failed || messages.hasErrors
  return if failed then 1 else 0
