#!/usr/bin/env python3
"""Check the links and anchors of the Markdown files of the repository and of the built website.

    python3 site/check_links.py                 # the Markdown files that git tracks
    python3 site/check_links.py --site _site    # the pages that site/build.py wrote to _site

Checked are links inside the repository or the site; links to other addresses are not followed.

In the Markdown files a relative link must point to an existing file or directory, and an anchor to a heading of the file
(with GitHub's rule for the anchors of headings) or an explicit `id`. An anchor on a Lean file is the full name of a
declaration, which only the website resolves; here the last part of the name must occur in the file. The stored
reviews in `research/` are left out: they describe older versions of the files.

On the website every link of the pages made by `site/build.py`, also of those in subdirectories, is checked with its
anchor, also the links into the API documentation. In the Markdown files of `site/pages`, links are relative to the
root of the repository; links to pages of the site are checked only in the built site.
A link `leanviz/#/d/NAME` to the declaration map must name a declaration in the data of the map: LeanViz
lists its bundles in `leanviz/data/projects.json` and the names of each, one per line, in `data/SLUG/names.txt.gz` (or
`names.txt`). The pages of doc-gen4 and the map itself are not searched for links. A link to the public address of the website that is
left in a page means that the part it points to was not built; these links are counted and reported.
"""

import argparse
import gzip
import html
import json
import re
import subprocess
import sys
from collections import Counter
from functools import lru_cache
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parent.parent
SITE = "https://formalconvexity.dev/"
EXTERNAL = re.compile(r"^(?:[a-z][a-z0-9+.-]*:|//)", re.I)
OLD = re.compile(r"research/(?:.*/)?(?:prompt|review)-[^/]*$")


# ---- Markdown

def without_code(text: str) -> str:
    """Remove fenced blocks and code spans, but keep the line numbers."""
    def blank(m: re.Match) -> str:
        return "\n" * m.group().count("\n")
    text = re.sub(r"^( *)(```|~~~).*?^ *\2 *$", blank, text, flags=re.S | re.M)
    return re.sub(r"(?<!`)(`+)(?!`)(?:(?!\n\s*\n).)*?(?<!`)\1(?!`)",
                  lambda m: "`code`" + blank(m), text, flags=re.S)


@lru_cache(maxsize=None)
def markdown_anchors(path: Path) -> frozenset:
    """The anchors GitHub gives the headings of a Markdown file, and explicit ones."""
    text = path.read_text(encoding="utf-8")
    body = re.sub(r"^( *)(```|~~~).*?^ *\2 *$", "", text, flags=re.S | re.M)
    seen: Counter = Counter()
    out = set(re.findall(r'<[a-z]+[^>]*\b(?:id|name)="([^"]+)"', body))
    for title in re.findall(r"^ {0,3}#{1,6}\s+(.*?)\s*#*\s*$", body, re.M):
        title = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", title)
        slug = re.sub(r"[^\w\- ]", "", title.strip().lower()).replace(" ", "-")
        out.add(slug + (f"-{seen[slug]}" if seen[slug] else ""))
        seen[slug] += 1
    return frozenset(out)


LINK = re.compile(r"\]\(\s*<?([^\s()<>]*(?:\([^\s()]*\)[^\s()<>]*)*)>?(?:\s+\"[^\"]*\")?\s*\)"
                  r"|^ {0,3}\[[^\]]+\]:\s*<?(\S+?)>?\s*$|<a\s[^>]*href=\"([^\"]*)\"", re.M)


# the pages written for the website: links as from the root of the repository, or to a page of the site
PAGES = "site/pages/"
SITE_LINK = re.compile(r"(?:\.(?:html|svg|png|pdf)|^leanviz/)$")


def check_markdown() -> tuple[int, list[str]]:
    listed = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "*.md"], cwd=ROOT,
                            check=True, capture_output=True, text=True).stdout
    files = sorted({f for f in listed.split("\0") if f and not OLD.search(f) and (ROOT / f).exists()})
    count, bad = 0, []
    for name in files:
        file = ROOT / name
        page = name.startswith(PAGES)
        text = without_code(file.read_text(encoding="utf-8"))
        if page:  # formulas are not links
            text = re.sub(r"\$\$.*?\$\$|(?<!\\)\$[^$\n]+\$", lambda m: "\n" * m.group().count("\n"), text, flags=re.S)
        for m in LINK.finditer(text):
            href = html.unescape(next(g for g in m.groups() if g is not None))
            if not href or EXTERNAL.match(href):
                continue
            count += 1
            path, _, anchor = href.partition("#")
            where = f"{name}:{text.count(chr(10), 0, m.start()) + 1}: {href}"
            base = ROOT if page else file.parent
            if page and SITE_LINK.search(path) and not (base / path).exists():
                continue  # a link to the site, checked in the built site
            target = (base / unquote(path)).resolve() if path else file
            if not target.exists() or not target.is_relative_to(ROOT):
                bad.append(f"{where}: no such file")
            elif anchor and target.suffix == ".md":
                if unquote(anchor) not in markdown_anchors(target):
                    bad.append(f"{where}: no such heading")
            elif anchor and target.suffix == ".lean":
                last = unquote(anchor).rsplit(".", 1)[-1]
                if not re.search(rf"(?<![\w']){re.escape(last)}(?![\w'])", target.read_text(encoding="utf-8")):
                    bad.append(f"{where}: the name does not occur in the file")
    return count, bad


# ---- the website

class Page(HTMLParser):
    """The links and the anchors of a page."""
    def __init__(self) -> None:
        super().__init__()
        self.links: list[str] = []
        self.ids: Counter = Counter()

    def handle_starttag(self, tag: str, attrs: list) -> None:
        if tag == "link" and ("rel", "canonical") in attrs:  # the public address of the page itself
            return
        for name, value in attrs:
            if name in ("href", "src") and value is not None and tag in ("a", "link", "img", "script"):
                self.links.append(value)
            if value and (name == "id" or (tag == "a" and name == "name")):
                self.ids[value] += 1


@lru_cache(maxsize=None)
def read_page(path: Path) -> Page:
    page = Page()
    page.feed(path.read_text(encoding="utf-8"))
    return page


def map_names(leanviz: Path) -> set[str]:
    """The declarations of the map, from its data."""
    names: set[str] = set()
    for project in json.loads((leanviz / "data" / "projects.json").read_text(encoding="utf-8")):
        packed = leanviz / "data" / project["slug"] / "names.txt.gz"
        data = gzip.decompress(packed.read_bytes()) if packed.exists() else packed.with_suffix("").read_bytes()
        names.update(data.decode("utf-8").split("\n"))
    return names - {""}


def check_site(site: Path) -> tuple[int, list[str], Counter]:
    site = site.resolve()
    pages = sorted(p for p in site.rglob("*.html") if p.relative_to(site).parts[0] not in ("docs", "leanviz"))
    if not pages:
        return 0, [f"{site}: no pages"], Counter()
    names = map_names(site / "leanviz") if (site / "leanviz").exists() else set()
    count, bad, absent = 0, [], Counter()
    for file in pages:
        page = read_page(file)
        name = file.relative_to(site).as_posix()
        bad += [f"{name}: the anchor {i} occurs {n} times" for i, n in page.ids.items() if n > 1]
        for href in page.links:
            if href.startswith(SITE):
                absent[href.removeprefix(SITE).split("/")[0].partition("#")[0] or "(start page)"] += 1
                continue
            if EXTERNAL.match(href):
                continue
            count += 1
            path, _, anchor = href.partition("#")
            base = site if path.startswith("/") else file.parent  # `/...`: from the root of the site, in 404.html
            target = (base / unquote(path.lstrip("/"))).resolve() if path else file
            if target.is_dir():
                target = target / "index.html"
            if not target.is_file() or not target.is_relative_to(site):
                bad.append(f"{name}: {href}: no such page")
            elif anchor.startswith("/d/") and target.parent.name == "leanviz":
                if unquote(anchor[3:]) not in names:
                    bad.append(f"{name}: {href}: no such declaration in the map")
            elif anchor and target.suffix == ".html" and unquote(anchor) not in read_page(target).ids:
                bad.append(f"{name}: {href}: no such anchor")
    return count, bad, absent


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--site", type=Path, help="the directory that site/build.py wrote")
    parser.add_argument("--complete", action="store_true",
                        help="fail also if a part of the site was not built, except the paper")
    args = parser.parse_args()
    if args.site is None:
        count, bad = check_markdown()
        absent: Counter = Counter()
    else:
        count, bad, absent = check_site(args.site)
    for part, n in sorted(absent.items()):
        text = f"{n} links to {SITE}{part}, which was not built here"
        if args.complete and not part.endswith(".pdf"):
            bad.append(text)
        else:
            print(f"note: {text}")
    if count == 0:
        bad.append("no links found")
    if bad:
        print("\n".join(bad))
        sys.exit(f"{len(bad)} problems in the links of the {'website' if args.site else 'Markdown files'}")
    print(f"OK: {count} links of the {'website' if args.site else 'Markdown files'}")


if __name__ == "__main__":
    main()
