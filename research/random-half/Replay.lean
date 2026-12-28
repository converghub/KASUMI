import Lean.Replay
import Lean.Util.Path

/-! Recheck local declarations against only the declared upstream imports.
No theorem, public or private, can be skipped by the replay. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := (args.filter fun s => !s.startsWith "Mathlib.").toArray.map String.toName
  let deps := (args.filter fun s => s.startsWith "Mathlib.").toArray.map String.toName
  let load (mods : Array Name) := importModules (mods.map fun m => {module := m}) {} 0
  let base ← load deps
  let source ← load names
  for n in names do
    if (base.getModuleIdx? n).isSome || (source.getModuleIdx? n).isNone then
      throw <| IO.userError s!"Unexpected local module {n}"
  let mut checked := base
  let mut count := 0
  let mut theorems := 0
  let mut safe := 0
  let mut duplicates := 0
  let mut omitted := 0
  unless source.header.moduleNames.all (fun n => names.contains n || (base.getModuleIdx? n).isSome) do
    throw <| IO.userError "Unrecognized dependency"
  for n in source.header.moduleNames.filter names.contains do
    let some i := source.getModuleIdx? n | throw <| IO.userError s!"Unknown module {n}"
    let md := source.header.moduleData[i.toNat]!
    let mut declarations : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Skipped theorem {ci.name}"
        IO.println s!"Compiler-only declaration {n} {ci.name}"
        omitted := omitted + 1
      else
        if let .axiomInfo _ := ci then throw <| IO.userError s!"Local axiom {ci.name}"
        if let some old := checked.toKernelEnv.find? ci.name then
          -- Imports may generate the same equation theorem in sibling modules.
          unless ci.isTheorem && old.isTheorem && old.levelParams == ci.levelParams &&
              old.type == ci.type && old.value? true == ci.value? true do
            throw <| IO.userError s!"Conflicting declarations for {ci.name}"
          IO.println s!"IDENTICAL {n} {ci.name}"
          duplicates := duplicates + 1
          continue
        safe := safe + 1
      declarations := declarations.insert ci.name ci
    checked ← checked.replay declarations
    -- Private compiler-generated helpers from separate modules can have
    -- the same user name. Keep the complete checked kernel environment
    -- and rebuild the elaborator wrapper at every module boundary.
    checked := Environment.ofKernelEnv checked.toKernelEnv
    for (_,ci) in declarations.toList do
      if ci.isTheorem then
        unless (checked.toKernelEnv.find? ci.name).any (·.isTheorem) do
          throw <| IO.userError s!"Missing theorem {ci.name}"
        theorems := theorems + 1
    count := count + 1
    IO.println s!"REPLAY {n}"
  unless count == names.size do throw <| IO.userError "Incomplete replay"
  IO.println s!"KERNEL modules={count} safe={safe} theorems={theorems} skipped_nonproofs={omitted} identical_theorem_copies={duplicates}"
