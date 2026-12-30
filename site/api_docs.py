"""Changes to the API documentation that doc-gen4 wrote, after the site is built.

* It loads nothing from another server: the polyfill is removed (current browsers do not need it), MathJax and the
  Lato and JuliaMono fonts are served from `docs/vendor/` (downloaded by `site/fetch_vendor.py`).
* The prefetch of the 3.7 MB of declaration data is removed; the scripts of the search and of the instance lists
  fetch the file themselves.
* The navigation frame of every page links back to the website.
* Each declaration of the library has a link to its page in the declaration map.

At the end every HTML page and stylesheet of the whole site is checked: none may load a script, a style or a font
from another server.

The changes are simple replacements of the text that doc-gen4 writes, one pass over each file.
"""

import html
import re
import shutil

import check_links
import fetch_vendor

SCRIPT_POLYFILL = re.compile(rb'<script\b[^>]*\ssrc="https://cdnjs\.cloudflare\.com/polyfill/[^"]*"[^>]*></script>')
PREFETCH = re.compile(rb'<link rel="prefetch" href="[^"]*declaration-data\.bmp" as="image"\s*/?>')
MATHJAX = b"https://cdn.jsdelivr.net/npm/mathjax@3/es5/"
FONTS = {
    b"https://cdnjs.cloudflare.com/ajax/libs/lato-font/3.0.0/css/lato-font.min.css": b"vendor/lato/css/lato-font.min.css",
    b"https://cdnjs.cloudflare.com/ajax/libs/juliamono/0.051/juliamono.css": b"vendor/juliamono/juliamono.css",
}
# a declaration up to its link to the source
DECLARATION = re.compile(rb'(<div class="decl" id="([^"]+)"><div class="[^"]*"><div class="gh_link">'
                         rb'<a href="[^"]*">source</a>)')
MAP_STYLE = b"\n.map_link { margin-left: 0.6em; }\n"

NAVBAR_BEFORE = "<h3>General documentation</h3>"
NAVBAR_LINKS = [("index.html", "start page"), ("topics/index.html", "theorems"), ("book-index.html", "book index"),
                ("findings.html", "findings"), ("search.html", "search"), ("imprint.html", "imprint")]

# what a page or a stylesheet loads from another server
REMOTE = r"""(?:https?:)?//"""
IN_HTML = re.compile(
    (rf"""<script\b[^>]*?\ssrc\s*=\s*["']?{REMOTE}"""
     rf"""|<link\b(?=[^>]*?\srel\s*=\s*["']?(?:stylesheet|preload|prefetch|preconnect|modulepreload|dns-prefetch)\b)"""
     rf"""[^>]*?\shref\s*=\s*["']?{REMOTE}""").encode(), re.I)
IN_CSS = re.compile(rf"""(?:@import\s+(?:url\(\s*)?|url\(\s*)["']?{REMOTE}""".encode(), re.I)
STYLE = re.compile(rb"<style\b[^>]*>(.*?)</style>", re.S | re.I)


def foreign(data: bytes, css: bool) -> list[bytes]:
    """The places of a stylesheet or a page that load something from another server."""
    if css:
        return [m.group() for m in IN_CSS.finditer(data)]
    out = [m.group() for m in IN_HTML.finditer(data)]
    for style in STYLE.findall(data):
        out += [m.group() for m in IN_CSS.finditer(style)]
    return out


def add_navigation(docs) -> None:
    navbar = docs / "navbar.html"
    text = navbar.read_text(encoding="utf-8")
    if text.count(NAVBAR_BEFORE) != 1:
        raise SystemExit(f"docs/navbar.html: expected {NAVBAR_BEFORE} once, no place for the links to the website")
    for path, _ in NAVBAR_LINKS:
        if not (docs.parent / path).is_file():
            raise SystemExit(f"docs/navbar.html: no page {path} to link to")
    links = "".join(f'<div class="nav_link"><a href="../{path}">{label}</a></div>' for path, label in NAVBAR_LINKS)
    navbar.write_text(text.replace(NAVBAR_BEFORE, "<h3>Convex analysis in Lean 4</h3>" + links + NAVBAR_BEFORE),
                      encoding="utf-8")


def map_links(data: bytes, root: bytes, names: set[str]) -> bytes:
    def add(m: re.Match) -> bytes:
        name = html.unescape(m.group(2).decode())
        if name not in names:
            return m.group()
        return (m.group(1) + b' <a class="map_link" href="' + root + b'../leanviz/#/d/' + m.group(2)
                + b'" title="axioms, uses and users in the declaration map">map</a>')
    return DECLARATION.sub(add, data)


def rewrite(data: bytes, root: bytes) -> bytes:
    """One page; `root` leads from it to `docs/`."""
    if b"cdn" in data:
        data = SCRIPT_POLYFILL.sub(b"", data).replace(MATHJAX, root + b"vendor/mathjax/es5/")
    return PREFETCH.sub(b"", data)


def finish(site, pages) -> None:
    docs = site.out / "docs"
    if not site.parts.docs:
        return
    names = set()
    if site.parts.leanviz:
        names = set(site.names.module_of) & check_links.map_names(site.out / "leanviz")
    needed, linked = set(), 0
    for file in docs.rglob("*.html"):
        data = file.read_bytes()
        root = b"../" * (len(file.relative_to(docs).parts) - 1) or b"./"
        new = rewrite(data, root)
        if b"vendor/mathjax/" in new:
            needed.add("mathjax/es5/tex-mml-chtml.js")
        relative = file.relative_to(docs).as_posix()
        if names and (relative == "ConvexAnalysis.html" or relative.startswith("ConvexAnalysis/")):
            new = map_links(new, root, names)
            linked += new.count(b'class="map_link"')
        if new != data:
            file.write_bytes(new)
    if names and not linked:
        raise SystemExit("docs: no declaration got a link to the map; has the output of doc-gen4 changed?")

    style = docs / "style.css"
    if style.is_file():
        data = style.read_bytes()
        for address, local in FONTS.items():
            if address in data:
                data = data.replace(address, local)
                needed.add(local.decode().removeprefix("vendor/"))
        style.write_bytes(data + MAP_STYLE)

    if needed:
        vendor = fetch_vendor.directory()
        missing = [n for n in sorted(needed) if not (vendor / n).is_file()]
        if missing:
            raise SystemExit(f"{vendor}: no {', '.join(missing)}; run python3 site/fetch_vendor.py first")
        shutil.copytree(vendor, docs / "vendor", dirs_exist_ok=True)
    add_navigation(docs)

    bad = []
    for pattern, css in (("*.html", False), ("*.css", True)):
        for file in site.out.rglob(pattern):
            bad += [f"{file.relative_to(site.out)}: {place.decode(errors='replace')}"
                    for place in foreign(file.read_bytes(), css)]
    if bad:
        raise SystemExit("loaded from another server:\n" + "\n".join(bad[:30]) + f"\n{len(bad)} places")
    print(f"docs: {linked} links to the declaration map; nothing is loaded from another server")
