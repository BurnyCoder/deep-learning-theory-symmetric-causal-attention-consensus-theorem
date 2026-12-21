import Lean
import Lean.Replay

/-! Reload only the imports, then submit the locally produced declarations
to Lean's kernel via Lean.Environment.replay. This program is separate from
the proof module. -/

open Lean

def main (args : List String) : IO Unit := do
  let (path, goal, isDefinition) ← match args with
    | [path] => pure (path, `CSA.symmetric_conjecture_two, false)
    | [path, "statement"] => pure (path,
        `Papers.arxiv_2411_04990.SymmetricConjectureMultiTopEigenvalueClustering, true)
    | [path, "bridge"] => pure (path, `Papers.arxiv_2411_04990.symmetric_multi_top, false)
    | _ => throw (IO.userError "Expected FILE.olean followed optionally by statement or bridge")
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData path
  let base ← importModules m.imports {} (trustLevel := 0)
  if base.contains goal then
    throw <| IO.userError "The target was already imported"
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut numThms := 0
  let mut skipped := 0
  for c in m.constants do
    if c.isUnsafe || c.isPartial then
      skipped := skipped + 1
    else
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Unexpected local axiom {c.name}"
      if let .thmInfo _ := c then
        numThms := numThms + 1
    decls := decls.insert c.name c
  IO.println s!"Local declarations: {decls.size}. Unsafe or partial declarations: {skipped}."
  IO.println s!"Theorem declarations (including generated ones): {numThms}."
  if skipped != 0 then
    throw <| IO.userError "Replay would skip one or more declarations"
  let checked ← base.replay decls
  match checked.find? goal, isDefinition with
  | some (.thmInfo _), false | some (.defnInfo _), true => pure ()
  | _, _ => throw <| IO.userError "The kernel did not return the expected declaration"
  IO.println s!"Kernel replay passed for {goal}."
