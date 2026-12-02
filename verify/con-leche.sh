#!/usr/bin/env bash
# Re-check the library and everything it imports with con-leche, an external Lean checker whose
# consistency is proved in Lean (https://github.com/leanprover/con-leche, Apache-2.0). Run from the
# repository root after `lake build ConvexAnalysis`.
#
# con-leche reads .olean files only up to format version 2 (Lean 4.36), so the declarations are
# first exported with lean4export (https://github.com/leanprover/lean4export, Apache-2.0), built
# with this repository's toolchain, into the NDJSON format that con-leche reads.
#
# Bump the two revisions together with the Lean toolchain when needed.
set -euo pipefail
CON_LECHE_REV=f619b39396be03e2a51ee96aa9ff20f9df6f3b78
LEAN4EXPORT_REV=26cd00e9c7aee06dffe313226ada0edafb58a717
root="$(pwd)"
work="${CON_LECHE_WORKDIR:-$(mktemp -d)}"
mkdir -p "$work"

fetch() { # fetch NAME REV
  if [ ! -d "$work/$1" ]; then
    git init -q "$work/$1"
    git -C "$work/$1" remote add origin "https://github.com/leanprover/$1"
  fi
  git -C "$work/$1" fetch -q --depth 1 origin "$2"
  git -C "$work/$1" checkout -q FETCH_HEAD
}

fetch lean4export "$LEAN4EXPORT_REV"
cp "$root/lean-toolchain" "$work/lean4export/lean-toolchain"
(cd "$work/lean4export" && lake build lean4export)

fetch con-leche "$CON_LECHE_REV"
(cd "$work/con-leche" && lake build con-leche)

lake env "$work/lean4export/.lake/build/bin/lean4export" ConvexAnalysis > "$work/export.ndjson"
"$work/con-leche/.lake/build/bin/con-leche" "$work/export.ndjson" | tee "$work/con-leche.log"
rm -f "$work/export.ndjson"
grep -q '^con-leche: accepted .* (--verified)$' "$work/con-leche.log"
