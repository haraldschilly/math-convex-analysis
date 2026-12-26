import ConvexAnalysis

/-!
# Theorems whose statements use only Mathlib

Lists every public theorem of the `ConvexAnalysis` modules whose statement mentions no constant
defined in this library, with its statement. Such a theorem is a general fact about Mathlib's
notions, so Mathlib may already have it (or gain it later), and it is the first place to look when
the library can rely on Mathlib instead of its own proof. Not a check, and not run by CI:

    lake env lean tools/MathlibOnly.lean > mathlib-only.txt

Statements are printed with full names, so most can be pasted into a scratch file that imports only
Mathlib, where `exact?`, `apply?` or a Loogle query (https://loogle.lean-lang.org) can look for
them without finding the library's own copy.
-/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let mut ours : NameSet := {}
  let mut decls : Array (Name × Name) := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mod.getRoot == `ConvexAnalysis do continue
    for c in data.constNames do
      ours := ours.insert c
      decls := decls.push (mod, c)
  let mut lines : Array String := #[]
  for (mod, c) in decls do
    if isPrivateName c || c.isInternalDetail then continue
    let some (.thmInfo info) := env.find? c | continue
    if info.type.getUsedConstants.any ours.contains then continue
    let stmt ← liftTermElabM <| withOptions (fun o => o.setBool `pp.fullNames true) do
      return toString (← ppExpr info.type)
    lines := lines.push s!"-- {mod}\ntheorem {c} :\n    {stmt.replace "\n" "\n    "}\n"
  let text := "\n".intercalate lines.toList
  logInfo m!"{lines.size} theorems with statements in Mathlib's language:\n\n{text}"
