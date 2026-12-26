import CoulombR3
import Lean.Util.CollectAxioms

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut coulombCount : Nat := 0
  let mut used : Array Name := #[]
  let standard := [`propext, `Classical.choice, `Quot.sound]
  for (name, _) in env.constants do
    if let some index := env.getModuleIdxFor? name then
      let modName := env.allImportedModuleNames[index.toNat]!
      if (`CoulombR3).isPrefixOf modName then
        coulombCount := coulombCount + 1
        for axiomName in ← Lean.collectAxioms name do
          if !used.contains axiomName then used := used.push axiomName
          if !standard.contains axiomName then
            logError m!"{modName}.{name} depends on {axiomName}"
  logInfo m!"CoulombR3: {coulombCount} declarations. Axioms: {used}"
