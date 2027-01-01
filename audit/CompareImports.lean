import Lean
import Lean.Util.FoldConsts

/-! Compare the exact proof closure with only the main paper module imported and
with the whole library imported. Generated equation theorems can be owned by
different modules depending on the import order. Check the actual constants
in both environments before reporting any such change of ownership.
R3 contains two proofs named eventually_const_mul_rpow_le. Require precisely
that one difference in proof bodies, the same type, and two successful
kernel checks of the unmodified proofs from Mathlib alone. -/

open Lean

namespace CompareImports

def root : Name := `CoulombR12.paper_statement

def owners (env : Environment) : IO (Std.HashMap Name Name) := do
  let mut seen : Std.HashMap Name Name := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.allImportedModuleNames[i.toNat]!
    unless (`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m do continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing constant {n}"
    if ci.isPartial || ci.isUnsafe then throw <| IO.userError s!"Invalid dependency {n}"
    if ci matches .axiomInfo _ then throw <| IO.userError s!"Project axiom {n}"
    seen := seen.insert n m
    for k in ci.getUsedConstantsAsSet do
      if !seen.contains k then todo := k :: todo
    if let .inductInfo info := ci then
      for k in info.all do
        if !seen.contains k then todo := k :: todo
  unless seen.contains root do throw <| IO.userError "Main theorem not found"
  return seen

def duplicate : Name := `CoulombR3.Section2.eventually_const_mul_rpow_le

/-- Check one of the two actual proofs in a separate extension of Mathlib. -/
def recheckProof (base : Kernel.Environment) (ci : ConstantInfo) : IO Unit := do
  let .thmInfo t := ci | throw <| IO.userError "Expected a theorem"
  unless t.name == duplicate && (base.find? t.name).isNone do
    throw <| IO.userError "Unexpected theorem or pre-existing declaration"
  match base.addDeclCore 0 0 (.thmDecl t) none with
  | .error e =>
    let message ← e.toMessageData {} |>.toString
    throw <| IO.userError s!"Kernel rejected {t.name}. {message}"
  | .ok checked =>
    let some (.thmInfo result) := checked.find? t.name |
      throw <| IO.userError "Missing checked theorem"
    unless ci == .thmInfo result && result.type.equal t.type && result.value.equal t.value do
      throw <| IO.userError "Rechecked theorem changed"

def compare (one full : Environment) (base : Kernel.Environment) : IO Unit := do
  let a ← owners one
  let b ← owners full
  unless a.size == b.size do throw <| IO.userError "Dependency sets differ in size"
  let mut left : Std.HashSet Name := {}
  let mut right : Std.HashSet Name := {}
  let mut theoremCount := 0
  let mut different := 0
  let mut bodyChanges := 0
  let mut lines := #[]
  for (n,m) in a do
    let some u := b[n]? | throw <| IO.userError s!"Dependency missing from full import {n}"
    let some x := one.find? n | throw <| IO.userError s!"Missing in manuscript import {n}"
    let some y := full.find? n | throw <| IO.userError s!"Missing in library import {n}"
    unless x.levelParams == y.levelParams && x.type.equal y.type do
      throw <| IO.userError s!"Type mismatch {n}"
    match x.value? (allowOpaque := true), y.value? (allowOpaque := true) with
    | some p, some q =>
      if n == duplicate then
        unless m == `CoulombR3.Section2.Remainder && u == `CoulombR3.Section2.Paths &&
            p != q do throw <| IO.userError "Unexpected pair of R3 proofs"
        recheckProof base x
        recheckProof base y
        bodyChanges := bodyChanges + 1
      else
        unless p.equal q do throw <| IO.userError s!"Body mismatch {n}"
    | none, none => pure ()
    | _, _ => throw <| IO.userError s!"Body presence mismatch {n}"
    unless n == duplicate || x == y do throw <| IO.userError s!"ConstantInfo mismatch {n}"
    if x matches .thmInfo _ then theoremCount := theoremCount + 1
    left := left.insert m
    right := right.insert u
    if m != u then different := different + 1
    let result := if n == duplicate then "twoCheckedProofs" else "identical"
    lines := lines.push s!"{n}\t{m}\t{u}\t{result}"
  unless bodyChanges == 1 do throw <| IO.userError "Missing R3 proof comparison"
  let out ← IO.getStdout
  out.putStrLn "declaration\tmanuscript_owner\tlibrary_owner\tcomparison"
  for row in lines.qsort (· < ·) do out.putStrLn row
  out.putStrLn s!"COMPARED declarations={a.size} theorems={theoremCount} manuscriptModules={left.size} libraryModules={right.size} ownerChanges={different} typeChanges=0 bodyChanges={bodyChanges} variantsRechecked=2"

end CompareImports

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  Lean.withImportModules #[{module := `CoulombR12.Manuscript}] {} fun one => do
    Lean.withImportModules #[{module := `CoulombR12}] {} fun full => do
      Lean.withImportModules #[{module := `Mathlib}] {} fun base => do
        for m in base.allImportedModuleNames do
          if (`CoulombR3).isPrefixOf m || (`CoulombR12).isPrefixOf m then
            throw <| IO.userError s!"Unexpected module in Mathlib base {m}"
        CompareImports.compare one full base.toKernelEnv
