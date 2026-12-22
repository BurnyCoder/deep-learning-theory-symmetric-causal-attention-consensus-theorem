import Lean
import Lean.Replay

/-!
Run as a separate Lean process. Read only the declaration data from the
specified local modules, rebuilding their kernel environment over the fixed
Mathlib imports. Include unused helpers in the axiom check.
-/
open Lean

private def libraries : Array Import := #[
  { module := `Mathlib.Analysis.InnerProductSpace.Spectrum },
  { module := `Mathlib.Analysis.SpecialFunctions.ExpDeriv },
  { module := `Mathlib.Analysis.Analytic.IsolatedZeros },
  { module := `Mathlib.MeasureTheory.Constructions.HaarToSphere },
  { module := `Mathlib.MeasureTheory.Measure.Hausdorff },
  { module := `Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace },
  { module := `Mathlib.Analysis.ODE.Gronwall },
  { module := `Mathlib.Tactic },
  { module := `Mathlib.Analysis.ODE.PicardLindelof },
  { module := `Mathlib.MeasureTheory.Measure.Haar.Unique },
  { module := `Mathlib.Analysis.InnerProductSpace.PiL2 },
  { module := `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic },
  { module := `Mathlib.LinearAlgebra.Eigenspace.Basic },
  { module := `Mathlib.Analysis.Complex.Polynomial.Basic },
  { module := `Mathlib.MeasureTheory.Constructions.Pi },
  { module := `Mathlib.LinearAlgebra.Matrix.Hermitian }
]

private def permitted := #[`propext, `Classical.choice, `Quot.sound]

private def checkAxioms (env : Environment) (roots : Array Name) : IO NameSet := do
  let visit : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, report) := (visit.run env).run {}
  for a in report.axioms do
    unless permitted.contains a do
      throw <| IO.userError s!"Unapproved transitive axiom {a}"
  IO.println s!"{roots.size} root(s), axioms {report.axioms}"
  return report.visited

private def checkTheorem (env : Environment) (goal : Name) (requiresNames : List Name)
    (expected : Option Expr := none) : IO Unit := do
  let some (.thmInfo info) := env.checked.get.find? goal
    | throw <| IO.userError s!"Missing theorem {goal}"
  if let some ty := expected then
    unless info.type == ty || (goal == `CSA.symmetric_conjecture_two &&
        Kernel.isDefEqGuarded env {} info.type ty) do
      throw <| IO.userError s!"Wrong type for {goal}"
  IO.print s!"{goal}: "
  let deps ← checkAxioms env #[goal]
  for n in requiresNames do
    unless deps.contains n do
      throw <| IO.userError s!"Expected {goal} to depend on {n}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "Expected the build directory"
  initSearchPath (← findSysroot)
  let mut env ← importModules libraries {} (trustLevel := 0)
  let core := `CSA.symmetric_conjecture_two
  let bridge := `Papers.arxiv_2411_04990.symmetric_multi_top
  let claim := `Papers.arxiv_2411_04990.SymmetricConjectureMultiTopEigenvalueClustering
  let bridgeType := mkForall `d .default (mkConst `Nat) (mkForall `n .default (mkConst `Nat)
    (mkApp2 (mkConst claim) (mkBVar 1) (mkBVar 0)))
  let mut all := #[]
  for name in #["SymmetricConjecture2", "DeepMindStatement", "DeepMindBridge",
                "Specification", "CheckPaper", "AllTime", "Witness"] do
    let (m, _) ← readModuleData (System.FilePath.mk dir / (name ++ ".olean"))
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for c in m.constants do
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"Unsafe or partial declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"Local axiom {c.name}"
      if env.contains c.name || decls.contains c.name then
        throw <| IO.userError s!"Duplicate name {c.name}"
      decls := decls.insert c.name c
      all := all.push c.name
    env ← env.replay decls
    for c in m.constants do
      unless (env.checked.get.find? c.name).isSome do
        throw <| IO.userError s!"Missing after replay: {c.name}"
    IO.println s!"{name}: {decls.size} declarations replayed"
    if name == "DeepMindBridge" then
      checkTheorem env bridge [core, claim, `Papers.arxiv_2411_04990.to_csa_flow] (some bridgeType)
      IO.print "Three research modules: "
      let _ ← checkAxioms env all
  IO.print "Including audit modules: "
  let _ ← checkAxioms env all
  let some (.defnInfo expected) := env.checked.get.find? `AttentionAudit.CoreType
    | throw <| IO.userError "Missing expected statement"
  checkTheorem env core [`CSA.CSAFlow, `CSA.proj, `CSA.normalized, `CSA.Represents.consensus,
    `CSA.Represents.exists_flow, `CSA.Represents.unique, `CSA.surface_visits] (some expected.value)
  checkTheorem env `AttentionAudit.core_checked [core] (some (mkConst `AttentionAudit.CoreType))
  checkTheorem env `AttentionAudit.paper [core, `AttentionAudit.forward, `AttentionAudit.mass_one]
    (some (mkConst `AttentionAudit.Paper))
  checkTheorem env `AttentionAudit.all_time [`Papers.arxiv_2411_04990.IsCausalAttentionSolution]
  checkTheorem env `AttentionAudit.Example.specialized
    [bridge, `AttentionAudit.paper, `AttentionAudit.all_time, `AttentionAudit.Example.rank]
  checkTheorem env `AttentionAudit.Example.positive_measure_without_half_space
    [`AttentionAudit.Example.L, `AttentionAudit.Example.specialized]
  IO.println "Kernel replay, dependency and type checks passed."

