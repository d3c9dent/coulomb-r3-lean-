import Lean
import Lean.Replay

open Lean

-- Replay only declarations owned by the CoulombR3 target. No project
-- declaration is available in the Mathlib-only starting kernel environment.
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{ module := `CoulombR3 }] {} fun env => do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    let mut skipped := 0
    for (n, ci) in env.constants do
      if let some i := env.getModuleIdxFor? n then
        let mod := env.allImportedModuleNames[i.toNat]!
        if (`CoulombR3).isPrefixOf mod then
          if ci.isUnsafe || ci.isPartial then
            skipped := skipped + 1
          if ci matches .axiomInfo _ then
            throw <| IO.userError s!"Unexpected project axiom {n}"
          decls := decls.insert n ci
    let target := `CoulombR3.mean_field_limit
    unless decls.contains target do
      throw <| IO.userError "Missing main theorem"
    IO.println s!"CoulombR3 declarations {decls.size}, partial or unsafe {skipped}"
    (← IO.getStdout).flush
    Lean.withImportModules #[{ module := `Mathlib }] {} fun base => do
      for n in base.allImportedModuleNames do
        if (`CoulombR3).isPrefixOf n then
          throw <| IO.userError s!"Unexpected module in base {n}"
      let verified ← base.toKernelEnv.replay decls
      let some (.thmInfo info) := verified.find? target |
        throw <| IO.userError "The main theorem was not replayed"
      unless info.type == (decls[target]!).type do
        throw <| IO.userError "Main theorem statement changed"
      IO.println s!"Kernel replay passed for {decls.size-skipped} declarations, including {target}."
