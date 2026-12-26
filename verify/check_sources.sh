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
# 5. Every Lean block of GETTING_STARTED.md and README.md is a part of a file in Examples/, which CI compiles. Lean blocks
#    are fenced as ```lean; other fences than ```toml and ```sh are rejected, so that no Lean code is missed.
#    The Lean names in the text of GETTING_STARTED.md are checked by verify/examples.sh.
# 6. No citation is split between its brackets, as in `[BC, Theorem 5.5] [BC]` or with a line break there: neither
#    doc-gen4 nor the index of cited results reads it as a link.
set -euo pipefail
fail=0
while IFS= read -r f; do
  m="$(printf '%s' "${f%.lean}" | tr / .)"
  if ! grep -Eq "^(public )?import ${m//./\\.}\$" ConvexAnalysis.lean; then
    echo "not imported in ConvexAnalysis.lean: $m"
    fail=1
  fi
done < <(find ConvexAnalysis -name '*.lean' | sort)
# `decide +native` also works through the options of `decide`, and `trustEvalAsAxioms` permits it. In an
# anonymous `example` no axiom check sees it, so it is excluded here.
forbidden='debug\.|#exit|native_decide|\+[[:space:]]*native|native[[:space:]]*:=|trustEvalAsAxioms'
forbidden="$forbidden|implemented_by|@\[extern"
if grep -rnE "$forbidden" ConvexAnalysis ConvexAnalysis.lean ||
    grep -nE "$forbidden|sorry|axiom" verify/NonVacuity.lean ||
    grep -rnE "$forbidden|sorry|axiom" Examples; then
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
examples = [p.read_text(encoding="utf-8") for p in sorted(pathlib.Path("Examples").glob("**/*.lean"))]
bad = False
for name in ("GETTING_STARTED.md", "README.md"):
    text = pathlib.Path(name).read_text(encoding="utf-8")
    blocks = re.findall(r"^```lean\n(.*?)^```", text, re.S | re.M)
    for b in blocks:
        if not any(b in e for e in examples):
            print(f"{name}: Lean block not found in Examples/:\n" + b)
            bad = True
    # an opening fence is every other fence line
    fences = re.findall(r"^\s*(?:>\s*)*(?:```|~~~)(.*)$", text, re.M)[::2]
    for f in fences:
        if f.strip() not in ("lean", "toml", "sh"):
            print(f"{name}: code block fenced as {f.strip()!r}; use lean, toml or sh")
            bad = True
    if fences.count("lean") != len(blocks):
        print(f"{name}: a Lean block is indented or not closed")
        bad = True
    if not blocks:
        print(f"{name}: no Lean block found")
        bad = True
sys.exit(bad)
PY
then
  fail=1
fi
if ! python3 - <<'PY'
import pathlib, re, sys
keys = re.findall(r"^@\w+\{([^,\s]+),", pathlib.Path("docs/references.bib").read_text(encoding="utf-8"), re.M)
split = re.compile(r"\[[^\[\]]+\]\s+\[(?:" + "|".join(map(re.escape, keys)) + r")\]")
files = [pathlib.Path("ConvexAnalysis.lean")] + [
    p for d in ("ConvexAnalysis", "Examples", "verify", "tools") for p in sorted(pathlib.Path(d).glob("**/*.lean"))]
bad = not keys
for p in files:
    text = p.read_text(encoding="utf-8")
    for m in split.finditer(text):
        print(f"{p}:{text.count(chr(10), 0, m.start()) + 1}: {' '.join(m.group().split())}")
        bad = True
sys.exit(bad)
PY
then
  echo "citation split between its brackets (see above): write [BC, Theorem 5.5][BC]"
  fail=1
fi
[ "$fail" = 0 ] && echo "OK: sources"
exit "$fail"
