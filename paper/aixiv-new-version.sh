#!/usr/bin/env bash
# Uploads the paper as a new version of aiXiv:2611.03751. Run it after a new tag `paper-vN.M`, from a
# checkout of that tag, with the changelog as the first argument. It needs a login (`npx aixiv login`).
#
#   paper/aixiv-new-version.sh "v1.1: ..."
#
# This publishes at once: the aixiv CLI ignores --dry-run together with --new-version (it published a
# version on 2026-11-30 that way), so the script refuses --dry-run. To test, run
# `npx aixiv publish --dry-run --source ARCHIVE --category math.OC` without --new-version.
#
# The archive holds paper.tex, references.bib, paper.bbl (if a build left one in paper/ or in
# $PAPER_BUILD_DIR) and binhex.tex with its source binhex.dtx (David Kastrup, from CTAN), which newtxsf
# needs and the aiXiv server lacks. The abstract is passed as plain text, since aiXiv would otherwise
# take the LaTeX source of the abstract (with `~` and macros). Sessions are never attached.
set -euo pipefail
changelog=${1:?usage: paper/aixiv-new-version.sh CHANGELOG [aixiv options]}
shift
for a in "$@"; do
  if [ "$a" = --dry-run ]; then echo "refusing --dry-run: aixiv would publish anyway" >&2; exit 2; fi
done
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir "$work/src" "$work/kastrup"
cp "$here/paper.tex" "$here/references.bib" "$work/src/"
for d in "${PAPER_BUILD_DIR:-}" "$here"; do
  if [ -n "$d" ] && [ -f "$d/paper.bbl" ]; then cp "$d/paper.bbl" "$work/src/"; break; fi
done
curl -sSfL -o "$work/kastrup.zip" https://mirrors.ctan.org/macros/generic/kastrup.zip
unzip -q "$work/kastrup.zip" -d "$work/kastrup"
(cd "$work/kastrup/kastrup" && tex -interaction=batchmode binhex.ins > /dev/null)
cp "$work/kastrup/kastrup/binhex.tex" "$work/kastrup/kastrup/binhex.dtx" "$work/src/"
tar czf "$work/source.tar.gz" -C "$work/src" .
python3 - "$here/paper.tex" > "$work/abstract.txt" <<'EOF'
import re, sys
s = open(sys.argv[1], encoding="utf-8").read()
a = " ".join(s.split(r"\begin{abstract}")[1].split(r"\end{abstract}")[0].split())
a = re.sub(r"\\fl\{([^}]*)\}", r"\\lfloor \1 \\rfloor", a)
print(a.replace("\\ ", " ").replace("{\\L}", "Ł").replace("\\L{}", "Ł").replace("~", " ").replace("{,}", ",").replace("---", "—").replace("--", "–"), end="")
EOF
echo "Archive: $(tar tzf "$work/source.tar.gz" | grep -v '^\./$' | tr '\n' ' ')"
npx -y aixiv@latest publish --yes --new-version 2611.03751 --changelog "$changelog" \
  --source "$work/source.tar.gz" --abstract "$(cat "$work/abstract.txt")" --no-sessions "$@"
