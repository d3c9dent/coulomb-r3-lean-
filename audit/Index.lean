import CoulombR12
import Lean.Util.FoldConsts
import Lean.DeclarationRange

/-! Source locations and direct project dependencies in the imported environment.
Run from the package root, redirecting standard output to a TSV file. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules : Std.HashMap Name Name := {}
  for (n, _) in env.constants do
    if let some i := env.getModuleIdxFor? n then
      let m := env.allImportedModuleNames[i.toNat]!
      if (`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m then
        modules := modules.insert n m
  let mut lines : Array String := #[]
  for (n,m) in modules do
    let some ci := env.find? n | throwError "missing constant {n}"
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .ctorInfo _ => "constructor"
      | .quotInfo _ => "quotient"
      | .recInfo _ => "recursor"
    let safety := if ci.isUnsafe then "unsafe" else if ci.isPartial then "partial" else "checked"
    let mut start := 0
    let mut stop := 0
    if let some rs ← findDeclarationRanges? n then
      start := rs.selectionRange.pos.line
      stop := rs.range.endPos.line
    let mut deps : Array String := #[]
    for t in ci.getUsedConstantsAsSet do
      if modules.contains t then deps := deps.push t.toString
    let direct := String.intercalate " " (deps.qsort (· < ·)).toList
    lines := lines.push s!"{n}\t{kind}\t{m}\t{start}\t{stop}\t{safety}\t{direct}"
  let out ← IO.getStdout
  out.putStrLn "declaration\tkind\tmodule\tstart\tend\tstatus\tdependencies"
  for s in lines.qsort (· < ·) do out.putStrLn s
