#!/usr/bin/env python3
r"""Build the project website.

Usage: python3 site/build.py OUTPUT_DIR --docstrings JSON [--api-docs DOC_DIR] [--leanviz DIR] [--paper PDF]

`JSON` is the output of `lake env lean tools/Docstrings.lean`: the names that pages may link and the source
of the index of cited results. `DOC_DIR` is doc-gen4's output (`docbuild/.lake/build/doc`); it is copied to
`OUTPUT_DIR/docs`. `DIR` is a LeanViz site (https://github.com/keithadler/leanviz: its `site/` with the bundle
in `data/`); it is copied to `OUTPUT_DIR/leanviz`, a browsable map of the declarations and their dependencies.
`PDF` is the newest paper release; it is copied to `OUTPUT_DIR` as `schilly-convex-analysis-lean4.pdf`.
Requires the packages `markdown`, `latex2mathml` and `pygments`. `verify/check_site.sh` builds the site with
stand-ins for the API documentation and the map and checks its links.

The modules next to this file: `render.py` (Markdown to HTML), `mathml.py`, `lean_source.py` (statements from
the sources, names, highlighting), `shell.py` (what surrounds a page), `preview_image.py`, `book_index.py`.

## The pages

* Files of the repository, listed in `REPO_PAGES`.
* Every `site/pages/**/*.md`, at the same path under the root of the site, with `.html`: `site/pages/topics/x.md`
  is `topics/x.html`. There is no list to edit. A file whose name starts with `_` is no page of its own.
* The index of cited results, `404.html`, and what the generator modules add.

A file in `site/pages` starts with a comment block of metadata, one `key: value` per line:

    <!--
    title: Convex functions
    description: One sentence for search engines and link previews.
    parent: topics/index.html
    label: Convex functions
    toc: yes
    -->

`title` and `description` are required. `parent` is the output path of the page above in the breadcrumb
(default `index.html`). `label` is the name in the breadcrumb, if not the title. `toc: yes` lists the `##`
headings at the top. The browser tab shows `title · Convex analysis in Lean 4`.

## Links

Write a link to a file of the repository as in the Markdown files at the root, relative to the root of the
repository: `CONTENTS.md`, `ConvexAnalysis/Prox.lean#ConvexAnalysis.prox`, `Examples/Lasso.lean`. Write a link to
a page of the site by its output path, relative to the root of the site, also from a subfolder:
`topics/index.html`, `book-index.html`, `docs/ConvexAnalysis.html`, `leanviz/#/d/ConvexAnalysis.fista_rate`.
`README.md` is no page of the site; links to it go to the start page.

## What the text of a page may use

* `$...$` and `$$...$$`: maths, made into MathML at build time (`\$` is a dollar sign). Write operator names as
  `\operatorname{prox}`; a command that the converter does not know fails the build.
* Fenced blocks `lean` are highlighted.
* `{{figure: NAME}}`, on a line of its own, puts in a figure; the names are those of `site/figures/__init__.py`.
* A name of a declaration in backticks links to its API page, written in full (`ConvexAnalysis.fista_rate`) or
  without the prefix if that is unambiguous. A name that starts with `ConvexAnalysis.` and is no declaration or
  module fails the build. This holds for the pages of `site/pages` and `GETTING_STARTED.md`.
* `{{statement: ConvexAnalysis.fista_rate}}`, on a line of its own, shows the statement as the source has it,
  with links to the API page and the map. `{{statement: fista_rate, variables}}` adds the `variable` commands in
  scope.
* `{{count: NAME}}`: a number from the build; `NAME` is `declarations`, `theorems`, `definitions`, `files`,
  `cited results` or `works`.

## Generator modules

A module in `GENERATORS`, `site/NAME.py`, is used if the file exists. It may define

* `pages(site) -> list[shell.Page]`: more pages (import from `shell`, not from `build`). `site` is a `Site`;
  `site.markdown(text)` converts Markdown with all of the above. The links in `Page.body` follow the same
  rules. A page with the path of an existing one replaces it (so `findings.html` can be made anew).
  `Page.source`, a path of the repository, makes links to that file go to the page.
* `finish(site, pages)`: runs after all pages are written, with `pages` by path; for files of its own, such as
  a search index or changes to the API pages, in `site.out`.
"""

import argparse
import html
import importlib
import json
import re
import shutil
import sys
from dataclasses import dataclass, replace
from pathlib import Path

sys.dont_write_bytecode = True

import book_index  # noqa: E402
import lean_source  # noqa: E402
import preview_image  # noqa: E402
import render  # noqa: E402
import shell  # noqa: E402
from shell import REPO, SITE, Page  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
PAGE_DIR = ROOT / "site" / "pages"
INDEX = "book-index.html"
PAPER = "schilly-convex-analysis-lean4.pdf"
GENERATORS = ("examples", "findings", "search", "api_docs")

# pages from files of the repository: (source, output, title, description)
REPO_PAGES = [
    ("GETTING_STARTED.md", "getting-started.html", "Getting started",
     "Add the Lean library of convex analysis to a project, how its statements are set up, and a table of goals "
     "and theorems."),
    ("CONTENTS.md", "contents.html", "Contents", "The files of the library by topic, with what each one contains."),
    ("FINDINGS.md", "findings.html", "Findings",
     "Statements in the literature that are false as stated, gaps in proofs, and results with weaker hypotheses, "
     "with their Lean statements."),
    ("ROADMAP.md", "roadmap.html", "Roadmap", "What the library has, what is open and what is planned."),
    ("DESIGN.md", "design.html", "Design", "The choices behind the statements and definitions of the library."),
    ("CHECKS.md", "checks.html", "Build and checks",
     "How to build the library, what is checked on every push and what these checks do not show."),
    ("site/imprint.md", "imprint.html", "Imprint", "Who runs this website, licenses and privacy."),
]
TOC_PAGES = ("getting-started.html", "contents.html", "roadmap.html", "design.html", "findings.html")
# the repository pages whose names in backticks become links
LINKED = ("getting-started.html",)
# where a link into README.md goes; other anchors go to the start page
README_ANCHORS = {"use-of-ai": "trust.html", "what-it-covers": "topics/index.html", "papers": "papers.html",
                  "related-work": "related.html"}
# where the declaration map, a single page, gets its link to the imprint: (file, the text it goes before, link). The
# pages of the API documentation get theirs, with other links to the site, from `api_docs.py`.
IMPRINT_LINKS = {
    "leanviz": ("index.html", "</footer>", ' <a href="../imprint.html">Imprint</a>'),
}
SITE_FILES = (".html", ".css", ".svg", ".png", ".pdf", ".xml", ".txt", ".json", ".js")


@dataclass
class Parts:
    """The parts of the site that are built only if their input is given."""
    docs: bool
    leanviz: bool
    paper: bool

    def has(self, path: str) -> bool:
        """Whether the site has the part that a path relative to its root points to."""
        if path.startswith("docs/"):
            return self.docs
        if path.startswith("leanviz/"):
            return self.leanviz
        return path.partition("#")[0] != PAPER or self.paper


@dataclass
class Site:
    """What the build knows; generator modules get it."""
    out: Path
    parts: Parts
    names: lean_source.Names  # the declarations: `names.entries` is the content of `docstrings.json`
    index: dict  # the index of cited results, see `book_index.build_index`
    marks: dict
    bib: dict
    counts: dict

    def markdown(self, text: str, *, link: bool = True, toc: bool = False) -> str:
        return render.render(text, self.names, self.counts, link=link, toc=toc)


def site_path(href: str, parts: Parts, sources: dict[str, str]) -> str:
    """Map a link of the sources to a link of the site, relative to its root, or to an address."""
    if href.startswith(SITE) and parts.has(href.removeprefix(SITE)):
        return href.removeprefix(SITE) or "index.html"
    if re.match(r"^[a-z][a-z0-9+.-]*:|^[#/]", href, re.I):
        return href
    path, _, anchor = href.partition("#")
    if path == "README.md":
        return README_ANCHORS.get(anchor, "index.html")
    anchor = f"#{anchor}" if anchor else ""
    if path in sources:
        return sources[path] + anchor
    m = re.fullmatch(r"(ConvexAnalysis(?:/[A-Za-z0-9_]+)*)\.lean", path)
    if m:
        return f"{'' if parts.docs else SITE}docs/{m.group(1)}.html{anchor}"
    if not (ROOT / path).exists() and (path.endswith(SITE_FILES) or path.startswith("leanviz/")
                                       or path == "docs/"):
        return href if parts.has(path) else SITE + href
    return f"{REPO}/{'tree' if (ROOT / path).is_dir() else 'blob'}/main/{path}{anchor}"


def metadata(text: str, source: str) -> tuple[dict, str]:
    """The comment block at the start of a file of `site/pages`, and the rest."""
    m = re.match(r"<!--\n(.*?)\n-->\n", text, re.S)
    if not m:
        raise SystemExit(f"{source}: no metadata block at the start")
    out = {}
    for line in m.group(1).splitlines():
        key, colon, value = line.partition(":")
        if not colon or key.strip() not in ("title", "description", "parent", "label", "toc"):
            raise SystemExit(f"{source}: not understood in the metadata: {line}")
        out[key.strip()] = value.strip()
    for key in ("title", "description"):
        if not out.get(key):
            raise SystemExit(f"{source}: no {key}")
    return out, text[m.end():]


def finding_anchors(body: str) -> str:
    """Give the entries of the page of findings the anchors that the index of cited results links to."""
    def anchor(m: re.Match) -> str:
        title = html.unescape(re.sub(r"<[^>]+>", "", m.group(3)))
        return f'<li id="{book_index.slug(title)}">{m.group(1) or ""}{m.group(2)}'
    return re.sub(r"<li>(\s*<p>)?(<strong>(.*?)</strong>)", anchor, body, flags=re.S)


def convert(site: Site, source: str, text: str, **options) -> str:
    try:
        return site.markdown(text, **options)
    except ValueError as e:  # maths, names and directives
        raise SystemExit(f"{source}: {e}") from e


def built_in_pages(site: Site) -> list[Page]:
    out = []
    for source, path, title, description in REPO_PAGES:
        body = convert(site, source, (ROOT / source).read_text(encoding="utf-8"), link=path in LINKED,
                       toc=path in TOC_PAGES)
        if path == "findings.html":
            body = finding_anchors(body)
        out.append(Page(path, title, description, body, source=source))
    for file in sorted(PAGE_DIR.rglob("*.md")):
        if file.name.startswith("_"):  # a part of a page that a generator module makes
            continue
        source = file.relative_to(ROOT).as_posix()
        path = file.relative_to(PAGE_DIR).with_suffix(".html").as_posix()
        meta, text = metadata(file.read_text(encoding="utf-8"), source)
        body = convert(site, source, text, link=True, toc=meta.get("toc") == "yes")
        parent = "" if path == "index.html" else meta.get("parent", "index.html")
        out.append(Page(path, meta["title"], meta["description"], body, parent,
                        meta.get("label", "Home" if path == "index.html" else ""), source))
    out.append(Page(INDEX, "Index of cited results",
                    "From a theorem number in a book or paper to the Lean declarations whose docstrings cite it.",
                    book_index.render_page(site.index, site.marks, site.bib)))
    return out


def link_imprint(out: Path, part: str) -> None:
    """Add the link to the imprint to a generated part of the site; fail if its place is not found."""
    name, before, link = IMPRINT_LINKS[part]
    file = out / part / name
    text = file.read_text(encoding="utf-8")
    if text.count(before) != 1:
        raise SystemExit(f"{part}/{name}: expected {before} once, no place for the link to the imprint")
    file.write_text(text.replace(before, link + before), encoding="utf-8")


def counts(entries: list[dict], modules: list[str], index: dict) -> dict:
    theorems = sum(e["kind"] == "theorem" for e in entries)
    return {"declarations": len(entries), "theorems": theorems, "definitions": len(entries) - theorems,
            "files": len(modules), "works": len(index),
            "cited results": sum(row[0] != book_index.FORMULA for rows in index.values() for row in rows)}


def write(out: Path, path: str, text: str) -> None:
    (out / path).parent.mkdir(parents=True, exist_ok=True)
    (out / path).write_text(text, encoding="utf-8")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("output", type=Path)
    parser.add_argument("--docstrings", type=Path, required=True)
    parser.add_argument("--api-docs", type=Path, default=None)
    parser.add_argument("--paper", type=Path, default=None)
    parser.add_argument("--leanviz", type=Path, default=None)
    args = parser.parse_args()
    out: Path = args.output
    out.mkdir(parents=True, exist_ok=True)
    parts = Parts(docs=args.api_docs is not None, leanviz=args.leanviz is not None, paper=args.paper is not None)
    if parts.docs:
        shutil.copytree(args.api_docs, out / "docs", dirs_exist_ok=True)
    if parts.paper:
        shutil.copy(args.paper, out / PAPER)
    if parts.leanviz:
        shutil.copytree(args.leanviz, out / "leanviz", dirs_exist_ok=True)
        link_imprint(out, "leanviz")
    shutil.copy(ROOT / "site" / "style.css", out / "style.css")
    shutil.copy(ROOT / "site" / "static" / "favicon.svg", out / "favicon.svg")
    shutil.copytree(ROOT / "site" / "fonts", out / "fonts", dirs_exist_ok=True)
    preview_image.draw(out / "preview.png")

    index, marks, bib, _ = book_index.load(args.docstrings)
    entries = json.loads(args.docstrings.read_text(encoding="utf-8"))
    modules = lean_source.library_modules()
    site = Site(out, parts, lean_source.Names(entries, modules), index, marks, bib, counts(entries, modules, index))

    pages: dict[str, Page] = {}
    for page in built_in_pages(site):
        if page.path in pages:
            raise SystemExit(f"{page.path} is made twice: {pages[page.path].source} and {page.source}")
        pages[page.path] = page
    generators = [importlib.import_module(name) for name in GENERATORS
                  if (ROOT / "site" / f"{name}.py").exists()]
    for generator in generators:
        for page in getattr(generator, "pages", lambda site: [])(site):
            if not page.title or not page.description:
                raise SystemExit(f"{generator.__name__}: {page.path} has no title or description")
            old = pages.get(page.path)
            pages[page.path] = replace(page, source=page.source or (old.source if old else ""))

    sources = {p.source: p.path for p in pages.values() if p.source}
    for path, page in [*pages.items(), ("404.html", shell.NOT_FOUND)]:
        missing = path == "404.html"
        document = shell.document(page, pages, canonical=not missing)
        document = shell.map_links(document, lambda href: shell.relativize(
            site_path(href, parts, sources), path, absolute=missing))
        write(out, path, document)
    write(out, "sitemap.xml", shell.sitemap(pages))
    write(out, "robots.txt", shell.ROBOTS)
    # GitHub Pages must not run Jekyll over doc-gen4's output
    write(out, ".nojekyll", "")
    for generator in generators:
        getattr(generator, "finish", lambda site, pages: None)(site, pages)


if __name__ == "__main__":
    main()
