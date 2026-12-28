/-! verify.py supplies the imports and module list.
The dependency walk includes private and compiler-generated theorems. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let anchors := #[`Kasumi.Grid.Deep.Tide.lower_1024, `Kasumi.Grid.Deep.Tide.Profile.risk_1024, `Kasumi.Grid.Deep.Tide.Profile.lower_1024]
  let mut roots : Array Name := #[]
  let mut theorems : Array Name := #[]
  let mut omitted := 0
  let mut duplicates := 0
  for m in auditedModules do
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    let md := env.header.moduleData[i.toNat]!
    let mut count := 0
    for ci in md.constants do
      if let .axiomInfo _ := ci then
        unless ci.isUnsafe && ((ci.name.toString.splitOn "._spec_").length > 1 ||
            (ci.name.toString.splitOn "._elambda_").length > 1) do
          throwError "Local axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throwError "Unsafe theorem {ci.name}"
        omitted := omitted + 1
      else
        if roots.contains ci.name then
          unless theorems.contains ci.name && ci.isTheorem do throwError "Duplicate {ci.name}"
          duplicates := duplicates + 1
          continue
        roots := roots.push ci.name
      if ci.isTheorem then
        theorems := theorems.push ci.name
        count := count + 1
    IO.println s!"MODULE {m} constants={md.constants.size} theorems={count}"
  for t in anchors do
    unless theorems.contains t do throwError "Expected a local theorem: {t}"
  let visit : CollectAxioms.M Unit := do
    for n in roots do CollectAxioms.collect n
  let (_, checked) := (visit.run env).run {}
  for n in checked.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains n do
      throwError "Unexpected dependency {n}"
  IO.println s!"AXIOMS {checked.axioms}"
  IO.println s!"AUDIT modules={auditedModules.size} safe={roots.size} theorems={theorems.size} skipped_nonproofs={omitted} identical_theorem_copies={duplicates}"
  IO.println "THEOREM TYPES"
  for t in theorems do
    let some ci := env.find? t | throwError "Missing theorem {t}"
    let ty ← Elab.Command.liftTermElabM <| Meta.ppExpr ci.type
    IO.println s!"{t} : {ty}\n"
