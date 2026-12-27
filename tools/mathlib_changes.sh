#!/usr/bin/env bash
# What changed in Mathlib between two commits, as far as this library is concerned.
#
# Usage: tools/mathlib_changes.sh OLD_REV [NEW_REV]
#   OLD_REV  the Mathlib commit pinned before the update (`lake-manifest.json` at the previous commit)
#   NEW_REV  defaults to the commit checked out in `.lake/packages/mathlib`
#
# Prints
#   1. new Mathlib files in the directories this library imports from, and in the convex/optimization areas;
#   2. declarations added, removed or deprecated there (from the diff, so a moved lemma shows up twice);
#   3. Mathlib names used in ConvexAnalysis/ that were deprecated between the two commits;
#   4. the state of every Mathlib PR number mentioned in DESIGN.md, ROADMAP.md, README.md and CONTENTS.md (needs `gh`).
# The output is a starting point for a reader, not a decision: it over-reports.
set -euo pipefail
cd "$(dirname "$0")/.."
M=.lake/packages/mathlib
old=${1:?usage: tools/mathlib_changes.sh OLD_REV [NEW_REV]}
new=${2:-$(git -C "$M" rev-parse HEAD)}

# Directories of the Mathlib modules imported by the library, plus areas where new results are likely to matter.
mapfile -t dirs < <(
  { grep -rhoE --include='*.lean' '^(public )?import Mathlib(\.[A-Za-z0-9_]+)+' ConvexAnalysis \
      | sed -E 's/^(public )?import //; s/\./\//g; s/\/[^/]+$//'
    printf '%s\n' Mathlib/Analysis/Convex Mathlib/Geometry/Convex Mathlib/Analysis/InnerProductSpace \
      Mathlib/Analysis/LocallyConvex Mathlib/Topology/Semicontinuous Mathlib/Data/EReal Mathlib/Optimization
  } | sort -u | while read -r d; do [ -d "$M/$d" ] && echo "$d"; done)

echo "== Mathlib $old..$new: $(git -C "$M" rev-list --count "$old..$new") commits, ${#dirs[@]} directories =="
echo
echo "== 1. New files =="
git -C "$M" diff --name-only --diff-filter=A "$old" "$new" -- "${dirs[@]}" | sed 's/^/  /'
echo
echo "== 2. Declarations added (+), removed (-), deprecated (D) =="
decl='^[+-][[:space:]]*(@[[][^]]*[]][[:space:]]*)?(protected |private |noncomputable |nonrec )*(theorem|lemma|def|abbrev|structure|class|instance|inductive)[[:space:]]+[^[:space:]]+'
git -C "$M" diff -U0 "$old" "$new" -- "${dirs[@]}" \
  | awk -v re="$decl" '
      /^\+\+\+ b\// { file = substr($0, 7); next }
      /^\+.*@[[]deprecated/ { print "  D " file ": " substr($0, 2); next }
      $0 ~ re { line = $0; sub(/^[+-][[:space:]]*/, "", line); print "  " substr($0, 1, 1) " " file ": " line }' \
  | sed '/ private /d' | cut -c1-200
echo
echo "== 3. Deprecated Mathlib names that ConvexAnalysis/ uses =="
git -C "$M" diff -U0 "$old" "$new" -- Mathlib \
  | { grep -oE '^\+@\[deprecated[^]]*\][[:space:]]*(alias|theorem|lemma|def)?[[:space:]]*[A-Za-z0-9_.'"'"']+' || [ $? -eq 1 ]; } \
  | awk '{print $NF}' | sort -u | while read -r n; do
      short=${n##*.}
      if grep -rqw -- "$short" ConvexAnalysis; then echo "  $n"; fi
    done
echo
echo "== 4. Mathlib PRs named in DESIGN.md, ROADMAP.md, README.md, CONTENTS.md =="
if command -v gh >/dev/null; then
  grep -ohE '#[0-9]{5}' DESIGN.md ROADMAP.md README.md CONTENTS.md | sort -u | tr -d '#' | while read -r n; do
    gh pr view "$n" --repo leanprover-community/mathlib4 --json number,state,mergedAt,title \
      --template '  #{{.number}} {{.state}} {{if .mergedAt}}{{.mergedAt}} {{end}}{{.title}}{{"\n"}}' 2>/dev/null \
      || echo "  #$n (not found)"
  done
else
  echo "  gh not available"
fi
