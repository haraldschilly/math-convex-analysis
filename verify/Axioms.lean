import ConvexAnalysis

/-!
# Axiom check for the whole library

Every declaration of every `ConvexAnalysis` module, including private ones, may depend only on
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` shows up here as `sorryAx`, even under
`set_option warn.sorry false`, and an `axiom` declaration shows up as itself. CI runs this file:
`lake env lean verify/Axioms.lean` fails on any other axiom.

Since Lean 4.38 `Lean.collectAxioms` walks through the proofs of all imported modules again for
every declaration. This file therefore walks once through everything that the declarations of the
library use, directly or indirectly, and names for each forbidden axiom a declaration of the library
that depends on it. A declaration whose proof is not loaded would count as an axiom, so it cannot be
missed.
-/

open Lean Elab Command

/-- The constants that a declaration uses, in its type, its value and, for an inductive type, its
constructors. -/
def usedConstants (info : ConstantInfo) : Array Name :=
  let value := match info with
    | .defnInfo v => v.value.getUsedConstants
    | .thmInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  info.type.getUsedConstants ++ value

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  -- `source c` is the declaration of the library from which `c` was reached first
  let mut source : Std.HashMap Name Name := {}
  let mut stack : Array Name := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mod.getRoot == `ConvexAnalysis do continue
    for c in data.constNames do
      count := count + 1
      source := source.insert c c
      stack := stack.push c
  if count == 0 then
    throwError "no declarations found in `ConvexAnalysis` modules"
  let mut found : NameSet := {}
  let mut bad : Array MessageData := #[]
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    let some info := env.find? c | throwError "unknown constant {c}"
    if info.isAxiom then
      found := found.insert c
      if c ∉ allowed then bad := bad.push m!"{c}, used by {source[c]!}"
    for d in usedConstants info do
      unless source.contains d do
        source := source.insert d source[c]!
        stack := stack.push d
  unless bad.isEmpty do
    throwError m!"axioms outside {allowed}:\n{MessageData.joinSep bad.toList "\n"}"
  if found.isEmpty then
    throwError "no axiom found at all: the proofs are not loaded"
  logInfo m!"OK: {count} declarations, axioms within {allowed} ({source.size} constants visited)"
