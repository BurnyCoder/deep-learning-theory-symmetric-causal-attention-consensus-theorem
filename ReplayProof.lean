import Lean
import Lean.Replay

/-! Reload only the imports, then submit the locally produced declarations
to Lean's kernel via Lean.Environment.replay. This program is separate from
the proof module. -/

open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected the path to one .olean file")
  initSearchPath (← findSysroot)
  let (m, _) ← readModuleData path
  let base ← importModules m.imports {} (trustLevel := 0)
  let goal := `CSA.symmetric_conjecture_two
  if base.contains goal then
    throw <| IO.userError "The target theorem was already imported"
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
  let some (.thmInfo _) := checked.find? goal
    | throw <| IO.userError "The kernel did not return the target theorem"
  IO.println s!"Kernel replay passed for {goal}."
