#!/usr/bin/env bash
# Checks the website without building the API documentation and the declaration map. Run from the repository
# root after `lake build ConvexAnalysis`; needs python3 with the packages `markdown`, `latex2mathml` and
# `pygments` (the versions are pinned in .github/workflows).
# 1. The relative links and anchors of the Markdown files (site/check_links.py).
# 2. The index of cited results: how citations are read, and known pairs (site/test_book_index.py).
# 3. The statements read from the sources and the conversion of pages: maths, names, directives
#    (site/test_lean_source.py).
# 4. site/build.py builds the site from stand-ins for doc-gen4's output and for the map. The stand-ins have the
#    pages and the anchors that doc-gen4 makes: a page per module at the path of the module, an anchor with the
#    full name per declaration, `ref_KEY` for each entry of docs/references.bib. The map has the list of names.
#    The build fails on maths that cannot be converted, a name `ConvexAnalysis.…` that does not exist, a page
#    without title or description.
# 5. All links and anchors of the built pages (site/check_links.py --site).
# The website build in .github/workflows/docs.yml repeats 2, 4 and 5 with the real parts, so it finds a
# difference between doc-gen4 or LeanViz and the stand-ins.
# 6. Every name `ConvexAnalysis.…` in backticks in a library file is a declaration or a module of the library.
# With an argument, the site is written to that directory and kept.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
out="${1:-$tmp/site}"
python3 site/check_links.py
lake env lean tools/Docstrings.lean > "$tmp/docstrings.json"
python3 site/test_book_index.py "$tmp/docstrings.json"
python3 site/test_lean_source.py "$tmp/docstrings.json"
python3 - "$tmp/docstrings.json" <<'PY'
import json, pathlib, re, sys
known = {"ConvexAnalysis"}
for d in json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8")):
    known |= {d["name"], d["module"]}
known |= set(re.findall(r"^(?:public )?import (ConvexAnalysis[\w.]*)",
                        pathlib.Path("ConvexAnalysis.lean").read_text(encoding="utf-8"), re.M))
bad = count = 0
for path in sorted(pathlib.Path("ConvexAnalysis").rglob("*.lean")):
    for no, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        for name in re.findall(r"`(ConvexAnalysis(?:\.[^\s`.()\[\]{},:;]+)+)", line):
            count += 1
            if name not in known:
                bad += 1
                print(f"{path}:{no}: no public declaration or module {name}")
print(f"Checked {count} names in backticks, {bad} unknown.")
sys.exit(1 if bad or not count else 0)
PY
python3 - "$tmp" <<'PY'
import collections, gzip, html, json, pathlib, re, sys
tmp = pathlib.Path(sys.argv[1])
pages = collections.defaultdict(list)
for m in re.findall(r"^public import (ConvexAnalysis[\w.]*)|^import (ConvexAnalysis[\w.]*)",
                    pathlib.Path("ConvexAnalysis.lean").read_text(encoding="utf-8"), re.M):
    pages[m[0] or m[1]]
for d in json.loads((tmp / "docstrings.json").read_text(encoding="utf-8")):
    pages[d["module"]].append(d["name"])
pages["ConvexAnalysis"], pages["index"]
pages["references"] = ["ref_" + k for k in re.findall(
    r"^@\w+\{([^,\s]+),", pathlib.Path("docs/references.bib").read_text(encoding="utf-8"), re.M)]
for module, ids in pages.items():
    path = tmp / "doc" / (module.replace(".", "/") + ".html")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(f'<div id="{html.escape(i)}"></div>\n' for i in ids), encoding="utf-8")
names = [n for ids in pages.values() for n in ids]
bundle = tmp / "leanviz" / "data" / "stand-in"
bundle.mkdir(parents=True)
(bundle.parent / "projects.json").write_text(json.dumps([{"slug": bundle.name}]), encoding="utf-8")
(bundle / "names.txt.gz").write_bytes(gzip.compress("\n".join(names).encode()))
(tmp / "leanviz" / "index.html").write_text("<footer></footer>", encoding="utf-8")
(tmp / "doc" / "navbar.html").write_text("<h3>Library</h3>", encoding="utf-8")
PY
python3 site/build.py "$out" --docstrings "$tmp/docstrings.json" --api-docs "$tmp/doc" --leanviz "$tmp/leanviz"
python3 site/check_links.py --site "$out" --complete
