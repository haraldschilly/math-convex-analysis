"""The search of the website: `search.html`, the index in `search/*.json` and the script `search.js`.

The index has two files, both loaded only when somebody searches:

* `search/pages.json`: the headings of the pages, the rows of the index of cited results and the entries of the
  page of findings;
* `search/decls.json`: every declaration of the library with the first sentence of its docstring, and the titles of
  the modules.

`finish` reads the headings and the findings from the HTML of the pages, so it needs no list of its own.
`site/test_search.js` checks the ranking.
"""

import html
import json
import re
from html.parser import HTMLParser
from pathlib import Path

import book_index
import shell
from shell import Page

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "ConvexAnalysis."

BODY = """<h1>Search</h1>
<form class="search-form" role="search" action="search.html" method="get">
<label for="q">Words, a Lean name, or a result such as <code>BC 13.37</code></label>
<input type="search" id="q" name="q" autocomplete="off" spellcheck="false">
</form>
<p id="search-status" role="status"></p>
<div id="search-results"></div>
<noscript><p>The search needs JavaScript. Without it, use the <a href="book-index.html">index of cited results</a>
for a theorem number of a book or paper, and the search field of the <a href="docs/index.html">API
documentation</a> for a Lean name.</p></noscript>
<p class="search-help">The search looks at the headings of the pages, the <a href="book-index.html">index of cited
results</a>, the <a href="findings.html">findings</a>, and at every declaration with the first sentence of its
docstring. All words must occur. The index is loaded when you first type.</p>
<script src="search.js" defer></script>"""


def pages(site) -> list[Page]:
    return [Page("search.html", "Search", "Search the pages, the results of books and the declarations of the library.",
                 BODY)]


def text_of(fragment: str) -> str:
    fragment = re.sub(r"<math\b.*?</math>", " ", fragment, flags=re.S)
    return " ".join(html.unescape(re.sub(r"<wbr>", "", re.sub(r"<(?!wbr>)[^>]*>", " ", fragment))).split())


def plain(doc: str) -> str:
    """A sentence of a docstring without the Markdown."""
    doc = book_index.CITATION.sub(r"\1", doc)
    doc = re.sub(r"\[([^\[\]]+)\]\([^)]*\)", r"\1", doc)
    doc = re.sub(r"\[([^\[\]]+)\]\[[\w-]*\]", r"\1", doc)
    return " ".join(doc.replace("**", "").replace("`", "").split())


def summary(doc: str) -> str:
    found = book_index.sentences(doc or "")
    text = plain(found[0]) if found else ""
    return text if len(text) <= 260 else text[:260].rsplit(" ", 1)[0] + " …"


def module_head(module: str) -> tuple[str, str]:
    """The title of a module docstring and its first paragraph."""
    path = ROOT / (module.replace(".", "/") + ".lean")
    text = path.read_text(encoding="utf-8") if path.exists() else ""
    m = re.search(r"^/-!\s*\n?#\s+(.+)\n\s*\n((?:(?!##|-/).+\n)*)", text, re.M)
    return (plain(m.group(1)), plain(m.group(2))) if m else ("", "")


def address(path: str, anchor: str = "") -> str:
    path = "" if path == "index.html" else path
    return path + (f"#{anchor}" if anchor else "")


def headings(page: Page) -> list[list]:
    """`[address, heading, title of the page]`, the page itself first."""
    out = [[address(page.path), page.title, ""]]
    for m in re.finditer(r'<h([23])\b[^>]*\bid="([^"]+)"[^>]*>(.*?)</h\1>', page.body, re.S):
        out.append([address(page.path, html.unescape(m.group(2))), text_of(m.group(3)).rstrip(" #"), page.title])
    return out


class Entries(HTMLParser):
    """The entries of the page of findings: the elements `li`, `article` or `section` with an anchor, and their text."""

    def __init__(self) -> None:
        super().__init__()
        self.open: list[list] = []  # [tag, anchor, title, text, depth]
        self.done: list[list] = []
        self.title = 0

    def handle_starttag(self, tag, attrs):
        anchor = dict(attrs).get("id")
        for entry in self.open:
            entry[4] += tag == entry[0]
        if anchor and tag in ("li", "article", "section"):
            self.open.append([tag, anchor, "", "", 0])
        elif tag in ("strong", "h3", "h4"):
            self.title += 1

    def handle_endtag(self, tag):
        if tag in ("strong", "h3", "h4") and self.title:
            self.title -= 1
            if self.open and self.open[-1][2]:
                self.open[-1][2] += "\n"  # the first one is the title
        for entry in list(self.open):
            if entry[0] != tag:
                continue
            if entry[4]:
                entry[4] -= 1
            else:
                self.open.remove(entry)
                self.done.append(entry)

    def handle_data(self, data):
        for entry in self.open:
            entry[3] += data
            if self.title and "\n" not in entry[2]:
                entry[2] += data


def findings(page: Page) -> list[list]:
    """`[address, title, text]` of the entries of the page of findings."""
    parser = Entries()
    # without maths, the permalinks `#` and the labels of folded parts
    parser.feed(re.sub(r"<math\b.*?</math>|<a\b[^>]*>#</a>|<summary>.*?</summary>", " ", page.body, flags=re.S))
    out = []
    for _, anchor, title, text, _ in parser.done:
        title = " ".join(title.split()).rstrip(" .:#")
        if title:
            text = " ".join(text.split()).removeprefix(title).lstrip(" .:")
            out.append([address(page.path, anchor), title, text[:400]])
    return out


def book_rows(site) -> list[list]:
    """`[address, "BC Theorem 13.37", authors, declarations]` for every row of the index of cited results."""
    out = []
    for key in book_index.results_first(site.index, site.bib):
        for row, uses in site.index[key].items():
            kind, number, place = row
            label = f"{key} {kind} {number}{' ' + place if place else ''}"
            if kind == book_index.NUMBERED:
                label = f"{key} {number}"
            names = [u.name.removeprefix(PREFIX) for u in sorted(uses, key=lambda u: (not u.first, bool(u.tags)))]
            out.append(["book-index.html#" + book_index.row_anchor(key, *row), label, site.bib[key]["authors"],
                        " ".join(names[:8])])
    return out


def index(site, pages: dict[str, Page]) -> tuple[dict, dict]:
    """The content of the two files."""
    heads = [h for path, page in sorted(pages.items()) if path not in ("search.html", "book-index.html", "findings.html")
             for h in headings(page)]
    heads += [[address(p), pages[p].title, ""] for p in ("book-index.html", "findings.html") if p in pages]
    front = {"docs": "" if site.parts.docs else shell.SITE, "map": "" if site.parts.leanviz else shell.SITE,
             "pages": heads, "books": book_rows(site),
             "findings": findings(pages["findings.html"]) if "findings.html" in pages else []}
    modules = sorted({e["module"] for e in site.names.entries})
    number = {m: i for i, m in enumerate(modules)}
    decls = [[e["name"].removeprefix(PREFIX), number[e["module"]], int(e["kind"] == "def"), summary(e["doc"])]
             for e in site.names.entries]
    return front, {"modules": [[m.removeprefix(PREFIX), *module_head(m)] for m in modules], "decls": decls}


def finish(site, pages: dict[str, Page]) -> None:
    front, decls = index(site, pages)
    if not (front["findings"] and front["books"] and decls["decls"]):
        raise SystemExit("search: no findings, book results or declarations to index")
    (site.out / "search").mkdir(exist_ok=True)
    for name, content in (("pages", front), ("decls", decls)):
        (site.out / "search" / f"{name}.json").write_text(
            json.dumps(content, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    (site.out / "search.js").write_text((ROOT / "site" / "search.js").read_text(encoding="utf-8"), encoding="utf-8")
