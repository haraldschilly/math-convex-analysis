import ConvexAnalysis

/-!
# Axiom check for the whole library

Every declaration of every `ConvexAnalysis` module, including private ones, may depend only on
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` shows up here as `sorryAx`, even under
`set_option warn.sorry false`, and an `axiom` declaration shows up as itself. CI runs this file:
`lake env lean verify/Axioms.lean` fails on any other axiom.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  let mut bad : Array MessageData := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mod.getRoot == `ConvexAnalysis do continue
    for c in data.constNames do
      count := count + 1
      let axs ← liftCoreM (collectAxioms c)
      let extra := axs.toList.filter (· ∉ allowed)
      unless extra.isEmpty do bad := bad.push m!"{c}: {extra}"
  if count == 0 then
    throwError "no declarations found in `ConvexAnalysis` modules"
  unless bad.isEmpty do
    throwError m!"axioms outside {allowed}:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"OK: {count} declarations, axioms within {allowed}"
