#!/usr/bin/env bash
# Source checks that complement verify/Axioms.lean. Run from the repository root.
# 1. Every file under ConvexAnalysis/ is imported by ConvexAnalysis.lean, so `lake build` compiles
#    it and verify/Axioms.lean scans it.
# 2. No option or command that would get a proof past the kernel or hide part of a file, here and
#    in verify/NonVacuity.lean and Examples/ (which also may not contain `sorry` or `axiom`).
# 3. No line of ConvexAnalysis.lean or of a Lean file in ConvexAnalysis/, Examples/, verify/ and tools/
#    is longer than 100 characters (characters, not bytes); lines that contain a URL are exempt.
# 4. The examples use the library as a user would: each file in Examples/ imports ConvexAnalysis and
#    nothing else, has no private declaration, and no library file imports an example.
# 5. Every Lean block of GETTING_STARTED.md is a part of a file in Examples/, which CI compiles.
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
    grep -nE 'debug\.|#exit|native_decide|implemented_by|@\[extern|sorry|axiom' verify/NonVacuity.lean ||
    grep -rnE 'debug\.|#exit|native_decide|implemented_by|@\[extern|sorry|axiom' Examples; then
  echo "forbidden option or command (see above)"
  fail=1
fi
if ! find ConvexAnalysis ConvexAnalysis.lean Examples verify tools -name '*.lean' -print0 | sort -z |
    xargs -0 perl -CSD -ne 'chomp;
      if (length > 100 && !m{https?://}) {
        printf "%s:%d: %d characters\n", $ARGV, $., length; $bad = 1 }
      close ARGV if eof; END { $? = 1 if $bad }'; then
  echo "lines longer than 100 characters (see above): wrap them"
  fail=1
fi
while IFS= read -r f; do
  if [ "$(grep -E '^(public |meta )*import ' "$f")" != "import ConvexAnalysis" ]; then
    echo "$f: must import ConvexAnalysis and nothing else"
    fail=1
  fi
done < <(find Examples -name '*.lean' | sort)
if grep -rnE '(^|[[:space:]])private[[:space:]]' Examples --include='*.lean' ||
    grep -rnE '^(public |meta )*import Examples' ConvexAnalysis ConvexAnalysis.lean; then
  echo "private declaration in an example, or library file that imports an example (see above)"
  fail=1
fi
if ! python3 - <<'PY'
import pathlib, re, sys
text = pathlib.Path("GETTING_STARTED.md").read_text(encoding="utf-8")
examples = [p.read_text(encoding="utf-8") for p in sorted(pathlib.Path("Examples").glob("**/*.lean"))]
blocks = re.findall(r"^```lean\n(.*?)^```", text, re.S | re.M)
bad = [b for b in blocks if not any(b in e for e in examples)]
for b in bad:
    print("GETTING_STARTED.md: Lean block not found in Examples/:\n" + b)
if not blocks:
    print("GETTING_STARTED.md: no Lean block found")
sys.exit(bool(bad) or not blocks)
PY
then
  fail=1
fi
[ "$fail" = 0 ] && echo "OK: sources"
exit "$fail"
