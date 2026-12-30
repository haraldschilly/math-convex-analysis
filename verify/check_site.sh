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
#    The pages also load scripts and fonts from other servers as doc-gen4's do, and stand-ins for the files of
#    site/fetch_vendor.py are served instead.
#    The build fails on maths that cannot be converted, a name `ConvexAnalysis.…` that does not exist, a page
#    without title or description, something loaded from another server.
# 5. All links and anchors of the built pages (site/check_links.py --site), the changes to the API pages and,
#    with node, the ranking of the search (site/test_search.js).
# The website build in .github/workflows/docs.yml repeats 2, 4 and 5 with the real parts, so it finds a
# difference between doc-gen4 or LeanViz and the stand-ins.
# 6. Every name `ConvexAnalysis.…` in backticks in a library file is a declaration or a module of the library.
# 7. The pages of the examples show every line of their code, the index links them, and the code links the
#    library (site/test_examples.py). The links come from the `.ilean` files of `lake build Examples`.
# With an argument, the site is written to that directory and kept.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
out="${1:-$tmp/site}"
python3 site/check_links.py
lake build Examples
lake env lean tools/Docstrings.lean > "$tmp/docstrings.json"
python3 site/test_book_index.py "$tmp/docstrings.json"
python3 site/test_findings.py
python3 site/figures/test_figures.py "$tmp/docstrings.json"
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
    up = "../" * module.count(".") or "./"
    head = (f'<link rel="stylesheet" href="{up}style.css"/>'
            f'<link rel="prefetch" href="{up}/declarations/declaration-data.bmp" as="image"/>'
            '<script defer="true" src="https://cdnjs.cloudflare.com/polyfill/v3/polyfill.min.js?features=es6">'
            '</script><script defer="true" src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js">'
            "</script>\n")
    decl = ('<div class="decl" id="{0}"><div class="def"><div class="gh_link">'
            '<a href="https://github.com/">source</a></div></div></div>\n')
    path.write_text(head + "".join(decl.format(html.escape(i)) for i in ids), encoding="utf-8")
names = [n for ids in pages.values() for n in ids]
bundle = tmp / "leanviz" / "data" / "stand-in"
bundle.mkdir(parents=True)
(bundle.parent / "projects.json").write_text(json.dumps([{"slug": bundle.name}]), encoding="utf-8")
(bundle / "names.txt.gz").write_bytes(gzip.compress("\n".join(names).encode()))
(tmp / "leanviz" / "index.html").write_text("<footer></footer>", encoding="utf-8")
(tmp / "doc" / "navbar.html").write_text("<h3>General documentation</h3><h3>Library</h3>", encoding="utf-8")
(tmp / "doc" / "style.css").write_text(
    "@import url('https://cdnjs.cloudflare.com/ajax/libs/lato-font/3.0.0/css/lato-font.min.css');\n"
    "@import url('https://cdnjs.cloudflare.com/ajax/libs/juliamono/0.051/juliamono.css');\n", encoding="utf-8")
for name in ("mathjax/es5/tex-mml-chtml.js", "lato/css/lato-font.min.css", "juliamono/juliamono.css"):
    (tmp / "vendor" / name).parent.mkdir(parents=True, exist_ok=True)
    (tmp / "vendor" / name).write_text("", encoding="utf-8")
PY
SITE_VENDOR="$tmp/vendor" python3 site/build.py "$out" --docstrings "$tmp/docstrings.json" --api-docs "$tmp/doc" --leanviz "$tmp/leanviz"
python3 site/check_links.py --site "$out" --complete
python3 site/test_examples.py "$out"
# the API pages: nothing from other servers, the links to the map and to the website
page="$out/docs/ConvexAnalysis/Fista.html"
[ -f "$page" ] || page="$(find "$out/docs/ConvexAnalysis" -name '*.html' | sort | head -1)"
grep -q 'src="../vendor/mathjax/es5/tex-mml-chtml.js"' "$page"
grep -q 'class="map_link" href="../../leanviz/#/d/ConvexAnalysis\.' "$out"/docs/ConvexAnalysis/*.html
if grep -rqE 'cdnjs|jsdelivr|rel="prefetch"' "$out/docs"; then echo "docs: left in the API pages"; exit 1; fi
grep -q 'href="../search.html"' "$out/docs/navbar.html"
python3 - <<'PY'
import sys
sys.path.insert(0, "site")
import api_docs
for text, css in ((b'<script src="https://x.org/a.js">', False), (b'<link rel="stylesheet" href="//x.org/a.css">', False),
                  (b"<style>@import url('https://x.org/a.css');</style>", False),
                  (b'@font-face { src: url(https://x.org/a.woff2) }', True)):
    assert api_docs.foreign(text, css), text
assert not api_docs.foreign(b'<link rel="canonical" href="https://x.org/"><a href="https://x.org/">', False)
PY
if command -v node >/dev/null; then node site/test_search.js "$out"; else echo "note: no node, search not tested"; fi
