import CoulombR3
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command

#check @CoulombR3.mean_field_limit
#print axioms CoulombR3.mean_field_limit
#print CoulombR3.Section4.Main.RatesOn
#print CoulombR3.Section4.Main.OnEvent
#print CoulombR3.Section4.Main.MomentLimit
#print CoulombR3.Section4.Main.PathLimit
#print CoulombR3.Section4.Main.SolvesA
#print CoulombR3.Section4.Main.Dynamics

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.allImportedModuleNames.filter (fun m => (`CoulombR3).isPrefixOf m)
  let target := `CoulombR3.mean_field_limit
  let some (.thmInfo info) := env.checked.get.find? target | throwError "missing main theorem"
  unless info.type.getForallArity == 5 do
    throwError "main theorem has extra or missing input binders"
  let mut visited : NameSet := {}
  let mut owned : NameSet := {}
  let mut queue := #[target]
  while !queue.isEmpty do
    let n := queue.back!
    queue := queue.pop
    if visited.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.allImportedModuleNames[i.toNat]!
    unless (`CoulombR3).isPrefixOf mod do continue
    let some ci := env.checked.get.find? n | throwError "missing declaration {n}"
    if ci.isUnsafe || ci.isPartial then throwError "non-replayable reference {n}"
    visited := visited.insert n
    owned := owned.insert mod
    for k in ci.getUsedConstantsAsSet do
      if !visited.contains k then queue := queue.push k
  logInfo m!"Imported CoulombR3 modules including the root {mods.size}"
  logInfo m!"Direct and transitive local references from main {visited.toArray.size} in {owned.toArray.size} modules"
  let mut skipped := 0
  let mut skippedTheorems := 0
  for (n, ci) in env.constants do
    if ci.isUnsafe || ci.isPartial then
      if let some i := env.getModuleIdxFor? n then
        let mod := env.allImportedModuleNames[i.toNat]!
        if (`CoulombR3).isPrefixOf mod then
          logInfo m!"Outside kernel replay {mod} {n} unsafe={ci.isUnsafe} partial={ci.isPartial}"
          skipped := skipped + 1
          if ci matches .thmInfo _ then skippedTheorems := skippedTheorems + 1
  logInfo m!"Skipped by kernel replay {skipped}, theorems among them {skippedTheorems}, dependencies of main 0"
  let required := [
    `CoulombR3.Section1.proposition_bulk_proof,
    `CoulombR3.Section2.proposition_2_2_fan_physical,
    `CoulombR3.Section2.proposition_2_6_rough,
    `CoulombR3.Section2.Reduction.Blocks.proposition_2_11_reduce,
    `CoulombR3.Section3.Exterior.proposition_3_2_outside,
    `CoulombR3.Section3.Diagonal.proposition_3_3_diag,
    `CoulombR3.Section3.TwoChords.Paper.proposition_3_31_cycles,
    `CoulombR3.Section4.Main.solvesA, `CoulombR3.Section4.Main.equation_B,
    `CoulombR3.Section4.Main.characteristic_agrees, `CoulombR3.Section4.Main.rates,
    `CoulombR3.Section4.Main.moments, `CoulombR3.Section4.Main.fixed_paths,
    `CoulombR3.Section4.InitialWindow.proposition_4_6_finite,
    `CoulombR3.Section4.InitialWindow.lemma_4_5_window, `CoulombR3.Section4.MeanField.joined,
    `CoulombR3.Section4.Rates.proposition_4_1_rates,
    `CoulombR3.Section4.Energy.limits_high, `CoulombR3.Section4.Energy.peak_vanishes,
    `CoulombR3.Section4.Marginal.from_rates]
  for n in required do
    if !visited.contains n then throwError "missing step {n}"
    logInfo m!"verified reference {n}"
  for n in visited.toArray.qsort Name.lt do
    if n.toString.contains "proposition_" && !n.toString.contains "._" &&
        !n.toString.contains ".match_" then logInfo m!"dependency {n}"
  for n in #[`CoulombR3.Section1, `CoulombR3.Section2, `CoulombR3.Section3, `CoulombR3.Section4] do
    logInfo m!"{n} reference modules {(owned.toArray.filter n.isPrefixOf).size} / {(mods.filter n.isPrefixOf).size}"
  for n in mods.qsort Name.lt do
    logInfo m!"MODULE {n}"
