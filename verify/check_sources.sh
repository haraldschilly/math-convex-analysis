#!/usr/bin/env bash
# Source checks that complement verify/Axioms.lean. Run from the repository root.
# 1. Every file under ConvexAnalysis/ is imported by ConvexAnalysis.lean, so `lake build` compiles
#    it and verify/Axioms.lean scans it.
# 2. No option or command that would get a proof past the kernel or hide part of a file, here and
#    in verify/NonVacuity.lean (which also may not contain `sorry` or `axiom`).
set -euo pipefail
fail=0
while IFS= read -r f; do
  m="$(printf '%s' "${f%.lean}" | tr / .)"
  if ! grep -Eq "^(public )?import ${m//./\\.}\$" ConvexAnalysis.lean; then
    echo "not imported in ConvexAnalysis.lean: $m"
    fail=1
  fi
done < <(find ConvexAnalysis -name '*.lean' | sort)
if grep -rnE 'debug\.|#exit|native_decide|implemented_by|@\[extern' ConvexAnalysis ConvexAnalysis.lean ||
    grep -nE 'debug\.|#exit|native_decide|implemented_by|@\[extern|sorry|axiom' verify/NonVacuity.lean; then
  echo "forbidden option or command (see above)"
  fail=1
fi
[ "$fail" = 0 ] && echo "OK: sources"
exit "$fail"
