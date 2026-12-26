import ConvexAnalysis

/-!
# Docstrings of the library as JSON

Prints a JSON array with one object `{"name", "module", "doc"}` for every public declaration of the
`ConvexAnalysis` modules that has a docstring, including the fields of structures, in the order of
the names. Deprecated declarations are left out. `site/book_index.py` builds the index of cited
results from it; the workflow of the website runs

    lake env lean tools/Docstrings.lean > docstrings.json

The names come from the compiled library and not from a search in the source files, so namespaces
and generated names are the ones that the API documentation uses.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut out : Array (String × Json) := #[]
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    unless mod.getRoot == `ConvexAnalysis do continue
    for c in data.constNames do
      if isPrivateName c || c.isInternalDetail || Linter.isDeprecated env c then continue
      let some doc ← findDocString? env c | continue
      out := out.push (c.toString (escape := false), Json.mkObj
        [("name", .str (c.toString (escape := false))), ("module", .str mod.toString),
          ("doc", .str doc)])
  if out.isEmpty then
    throwError "no docstrings found in `ConvexAnalysis` modules"
  let sorted := out.qsort fun a b ↦ a.1 < b.1
  IO.println (Json.arr (sorted.map (·.2))).compress
