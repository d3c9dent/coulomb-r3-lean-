import CoulombR12
import Lean.DeclarationRange

/-! Check the table of manuscript references in the imported environment.
Every entry must resolve to a project theorem with a source location.
Print its type from ConstantInfo, including all the hypotheses.
The theorem bodies and axioms are verified separately by the kernel audits. -/

open Lean Elab Command

set_option maxHeartbeats 0
set_option pp.maxSteps 2000000

run_cmd do
  let env ← getEnv
  let raw ← IO.FS.readFile "audit/Targets.txt"
  let mut seen : Std.HashSet Name := {}
  let out ← IO.getStdout
  for rawName in raw.splitOn "\n" do
    if rawName.isEmpty then continue
    let n := rawName.toName
    if seen.contains n then throwError "Duplicate target {n}"
    let some (.thmInfo ci) := env.find? n | throwError "Not a theorem {n}"
    let some i := env.getModuleIdxFor? n | throwError "No source module for {n}"
    let mod := env.allImportedModuleNames[i.toNat]!
    unless (`CoulombR3).isPrefixOf mod || (`CoulombR12).isPrefixOf mod do
      throwError "Not a project theorem {n}"
    let some rs ← findDeclarationRanges? n | throwError "No declaration range for {n}"
    let a := rs.selectionRange.pos.line
    let b := rs.range.endPos.line
    unless 0 < a && a ≤ b do throwError "Invalid declaration range for {n}"
    let fmt ← liftTermElabM <| Lean.PrettyPrinter.ppExpr ci.type
    out.putStrLn s!"@@ {n} {mod} {a} {b}"
    out.putStrLn (fmt.pretty 124)
    seen := seen.insert n
  if seen.isEmpty then throwError "No targets in the manuscript table"
  out.putStrLn s!"@@ Total {seen.size} project theorem types"
