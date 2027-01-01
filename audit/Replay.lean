import Lean
import Lean.Replay

/-! Standalone audit. From an environment containing Mathlib alone, replay
all safe declarations owned by either project library, including declarations
not used by any theorem. Require every project theorem and every indexed
paper target. The other two replays reject partial and unsafe dependencies
outright, so the exclusion list below cannot hide such a theorem dependency. -/

open Lean

private def project (m : Name) : Bool :=
  (`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m

private def targets : IO (Std.HashSet Name) := do
  let raw ← IO.FS.readFile "audit/Targets.txt"
  let mut seen : Std.HashSet Name := {}
  for s in raw.splitOn "\n" do
    if s.isEmpty then continue
    let n := s.toName
    if seen.contains n then throw <| IO.userError s!"Duplicate manuscript target {n}"
    seen := seen.insert n
  for n in [`CoulombR12.theorem_A, `CoulombR12.paper_statement,
            `CoulombR12.weighted_of_rates, `CoulombR12.Rates.normalizedWeighted,
            `CoulombR12.Rates.proposition_rates, `CoulombR12.negative_example] do
    unless seen.contains n do throw <| IO.userError s!"Missing required target {n}"
  return seen

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let check ← targets
  Lean.withImportModules #[{ module := `CoulombR12 }] {} fun env => do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    let mut excluded : Array String := #[]
    let mut revised := 0
    let mut thms := 0
    let mut unsafeCount := 0
    for (n, ci) in env.constants do
      let some i := env.getModuleIdxFor? n | continue
      let m := env.allImportedModuleNames[i.toNat]!
      unless project m do continue
      if (`CoulombR12).isPrefixOf m then revised := revised + 1
      if ci matches .axiomInfo _ then
        throw <| IO.userError s!"Unexpected project axiom {n}"
      if ci.isPartial || ci.isUnsafe then
        let recAux := ci.isPartial && !ci.isUnsafe && n.toString.endsWith "._unsafe_rec"
        let idxAux := ci.isUnsafe && !ci.isPartial && n.toString.endsWith ".ctorIdx._impl"
        unless !check.contains n && (recAux || idxAux) do
          throw <| IO.userError s!"Unexpected partial or unsafe declaration {n}"
        if ci.isUnsafe then unsafeCount := unsafeCount + 1
        excluded := excluded.push s!"Compiler auxiliary excluded by Lean.Replay: {m} / {n}, partial {ci.isPartial}, unsafe {ci.isUnsafe}"
      if ci matches .thmInfo _ then thms := thms + 1
      decls := decls.insert n ci
    IO.println s!"Imported project declarations {decls.size}, R12 {revised}, R3 {decls.size-revised}."
    IO.println s!"Compiler auxiliaries: partial {excluded.size-unsafeCount}, unsafe {unsafeCount}. Project axioms 0."
    for s in excluded.qsort (· < ·) do IO.println s
    (← IO.getStdout).flush
    Lean.withImportModules #[{ module := `Mathlib }] {} fun base => do
      for m in base.allImportedModuleNames do
        if project m then throw <| IO.userError s!"Project module already in base {m}"
      let kernel := base.toKernelEnv
      for (n, _) in decls do
        if (kernel.find? n).isSome then throw <| IO.userError s!"Already present in base {n}"
      let verified ← kernel.replay decls
      let mut total := 0
      let mut totalThms := 0
      for (n, ci) in decls do
        if ci.isUnsafe || ci.isPartial then continue
        let some actual := verified.find? n | throw <| IO.userError s!"Missing replay {n}"
        unless actual.type == ci.type && actual.levelParams == ci.levelParams do
          throw <| IO.userError s!"Changed type or universe parameters {n}"
        unless actual.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
          throw <| IO.userError s!"Changed proof or definition {n}"
        total := total + 1
        if ci matches .thmInfo _ then
          unless actual matches .thmInfo _ do throw <| IO.userError s!"Not a theorem {n}"
          totalThms := totalThms + 1
      unless total + excluded.size == decls.size && thms > 0 && totalThms == thms do
        throw <| IO.userError s!"Incomplete declaration or theorem coverage"
      for n in check.toArray.qsort (fun a b => a.toString < b.toString) do
        let some (.thmInfo _) := decls[n]? | throw <| IO.userError s!"Unknown project theorem {n}"
        let some (.thmInfo _) := verified.find? n | throw <| IO.userError s!"Missing target {n}"
        IO.println s!"Replayed {n}"
      IO.println s!"Replayed every indexed target ({check.size})."
      IO.println s!"All {totalThms} project theorem types and proofs agree after replay."
      IO.println s!"Kernel replay passed for {total} imported project declarations."

