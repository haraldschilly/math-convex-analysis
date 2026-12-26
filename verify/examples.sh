#!/usr/bin/env bash
# Checks the worked examples in Examples/. Run from the repository root.
# 1. `lake build Examples --wfail`: every example compiles without a warning (so without `sorry`).
# 2. The axiom check of verify/Axioms.lean for the declarations of the examples. An anonymous `example`
#    leaves no declaration to scan; for these, step 1 excludes `sorry`, and verify/check_sources.sh
#    excludes `axiom` and `native_decide`.
set -euo pipefail
lake build Examples --wfail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
{
  find Examples -name '*.lean' | sort | sed 's/\.lean$//; s|/|.|g; s/^/import /'
  sed '/^import ConvexAnalysis$/d; s/`ConvexAnalysis/`Examples/g' verify/Axioms.lean
} > "$tmp/ExamplesAxioms.lean"
lake env lean "$tmp/ExamplesAxioms.lean"
