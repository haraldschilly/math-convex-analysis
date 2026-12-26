#!/usr/bin/env bash
# Checks the worked examples in Examples/. Run from the repository root.
# 1. `lake build Examples --wfail`: every example compiles without a warning (so without `sorry`).
# 2. The axiom check of verify/Axioms.lean for the declarations of the examples. An anonymous `example`
#    leaves no declaration to scan; for these, step 1 excludes `sorry`, and verify/check_sources.sh
#    excludes `axiom` and native computation.
# 3. The Lean names in the text of GETTING_STARTED.md exist: `#check` for every name in backticks.
set -euo pipefail
lake build Examples --wfail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
{
  find Examples -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g; s/^/import /'
  sed '/^import ConvexAnalysis$/d; s/`ConvexAnalysis/`Examples/g' verify/Axioms.lean
} > "$tmp/ExamplesAxioms.lean"
lake env lean "$tmp/ExamplesAxioms.lean"
python3 - > "$tmp/Names.lean" <<'PY'
import pathlib, re
text = pathlib.Path("GETTING_STARTED.md").read_text(encoding="utf-8")
text = re.sub(r"^```.*?^```", "", text, flags=re.S | re.M)
# words in backticks that are no names of declarations: variables, commands, names the reader
# chooses; single letters are skipped as well
other = {"hf", "hf.foo", "ConvexFun.foo", "main", "master", "of", "MyProject", "BC",
         "ConvexAnalysis", "Examples", "git", "lake", "import", "rev", "grep",
         "h", "h.gradient", "hf.lipschitzWith_prox", "exact?"}
names = set()
for code in re.findall(r"`([^`\n]+)`", text):
    head = code.split()[0]
    head = re.sub(r"(\.[12])+$", "", head)  # `foo.1`, `foo.2`: a direction of an equivalence
    if re.search(r"\.(lean|toml|json|md|bib|sh)$", head) or head in other or len(head) == 1:
        continue
    # a lone word must be a name; in a longer term only a head that looks like one
    if re.fullmatch(r"[A-Za-z_][\w']*(\.[\w']+)*", head) and (
            " " not in code or re.search(r"[A-Z_.]", head)):
        names.add(head)
assert len(names) > 20, "too few names found in GETTING_STARTED.md"
print("import ConvexAnalysis\nopen ConvexAnalysis")
for n in sorted(names):
    print(f"#check @{n}")
PY
if ! lake env lean "$tmp/Names.lean" > "$tmp/names.log" 2>&1; then
  grep -A3 error "$tmp/names.log"
  echo "GETTING_STARTED.md: a name in backticks does not exist (see above)"
  exit 1
fi
echo "OK: $(grep -c '^#check' "$tmp/Names.lean") names of GETTING_STARTED.md"
