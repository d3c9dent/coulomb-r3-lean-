import CoulombR12
import Lean.Util.CollectAxioms

open Lean Elab Command

-- Check the complete declaration dependency closures in the actual umbrella.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut base : Nat := 0
  let mut revised : Nat := 0
  let mut used : Array Name := #[]
  let standard := [`propext, `Classical.choice, `Quot.sound]
  for (name, ci) in env.constants do
    if let some index := env.getModuleIdxFor? name then
      let m := env.allImportedModuleNames[index.toNat]!
      if (`CoulombR12).isPrefixOf m || (`CoulombR3).isPrefixOf m then
        if (`CoulombR12).isPrefixOf m then revised := revised + 1
        else base := base + 1
        if ci matches .axiomInfo _ then logError m!"Project axiom {name}"
        for ax in ← Lean.collectAxioms name do
          if !used.contains ax then used := used.push ax
          if !standard.contains ax then logError m!"{m}.{name} depends on {ax}"
  if revised == 0 || base == 0 then logError "Empty project import"
  logInfo m!"R12 declarations {revised}. Imported R3 declarations {base}. Axioms {used}"
