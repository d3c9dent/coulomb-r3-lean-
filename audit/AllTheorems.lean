import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Check the project dependency closure of all project theorems.
The starting environment imports only Mathlib. Reject any partial or unsafe
declaration in the dependency closure before calling the kernel replay API.
The executable itself is outside the mathematics library. -/

open Lean

private def projectModule (env : Environment) (n : Name) : Option Name := do
  let i ← env.getModuleIdxFor? n
  let m := env.allImportedModuleNames[i.toNat]!
  guard ((`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m)
  return m

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{ module := `CoulombR12 }] {} fun env => do
    let root := `CoulombR12.paper_statement
    let mut todo : List Name := []
    let mut totalThms := 0
    for (n, ci) in env.constants do
      if ci matches .thmInfo _ then
        if (projectModule env n).isSome then
          totalThms := totalThms + 1
          todo := n :: todo
    let mut decls : Std.HashMap Name ConstantInfo := {}
    let mut modules : Std.HashSet Name := {}
    let mut thms := 0
    let mut revised := 0
    while !todo.isEmpty do
      let n := todo.head!
      todo := todo.tail!
      if decls.contains n then continue
      let some m := projectModule env n | continue
      let some ci := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
      if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Uncheckable dependency {n}"
      if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {n}"
      if ci matches .thmInfo _ then thms := thms + 1
      if (`CoulombR12).isPrefixOf m then revised := revised + 1
      decls := decls.insert n ci
      modules := modules.insert m
      for k in ci.getUsedConstantsAsSet do
        if !decls.contains k then todo := k :: todo
      if let .inductInfo info := ci then
        for k in info.all do
          if !decls.contains k then todo := k :: todo
    unless totalThms > 0 && thms == totalThms do
      throw <| IO.userError s!"Theorem coverage failure: {thms}/{totalThms}"
    IO.println s!"Dependency closure of all {totalThms} project theorems"
    IO.println s!"{decls.size} declarations, {thms} theorems, {modules.size} project modules."
    IO.println s!"R12 {revised}, R3 {decls.size-revised}, partial 0, unsafe 0, project axioms 0."
    for k in [root, `CoulombR12.theorem_A, `CoulombR12.mean_field_limit, `CoulombR12.C11.realize,
        `CoulombR12.Statement.conditions_iff, `CoulombR12.Statement.weighted_eq,
        `CoulombR12.Statement.singleton, `CoulombR12.weighted_of_rates,
        `CoulombR12.Rates.normalizedWeighted, `CoulombR12.Rates.proposition_rates] do
      let some (.thmInfo _) := decls[k]? | throw <| IO.userError s!"Missing theorem dependency {k}"
      IO.println s!"Uses {k}"
    (← IO.getStdout).flush
    Lean.withImportModules #[{ module := `Mathlib }] {} fun base => do
      for m in base.allImportedModuleNames do
        if (`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m then
          throw <| IO.userError s!"Unexpected project module in base {m}"
      let kernel := base.toKernelEnv
      for (n, _) in decls do
        if (kernel.find? n).isSome then throw <| IO.userError s!"Already present in base {n}"
      let checked ← kernel.replay decls
      for (n, expected) in decls do
        let some actual := checked.find? n | throw <| IO.userError s!"Missing replay {n}"
        unless actual.type == expected.type && actual.levelParams == expected.levelParams do
          throw <| IO.userError s!"Changed type {n}"
        unless actual.value? (allowOpaque := true) == expected.value? (allowOpaque := true) do
          throw <| IO.userError s!"Changed proof or definition {n}"
        if expected matches .thmInfo _ then
          unless actual matches .thmInfo _ do throw <| IO.userError s!"Not a theorem {n}"
      IO.println s!"Kernel replay passed for the full proof closure of every imported project theorem."
      IO.println s!"All {decls.size} declaration types and bodies agree. Skipped 0."
