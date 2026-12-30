"""What every page has around its text: head, navigation, breadcrumb, footer; and the files for
browsers and search engines: `404.html`, `sitemap.xml`, `robots.txt`.

The links are written relative to the root of the site, `relativize` turns them into links from the page.
"""

import html
import posixpath
import re
from dataclasses import dataclass

REPO = "https://github.com/haraldschilly/math-convex-analysis"
SITE = "https://formalconvexity.dev/"
NAME = "Convex analysis in Lean 4"

# navigation and footer: (path, label). A link to a part that was not built goes to the public website.
NAV = [("getting-started.html", "Getting started"), ("topics/index.html", "Theorems"),
       ("examples/index.html", "Examples"), ("book-index.html", "Book index"), ("findings.html", "Findings"),
       ("trust.html", "Trust"), ("papers.html", "Papers"), ("docs/index.html", "API"), ("leanviz/", "Map"),
       ("search.html", "Search"), (REPO, "GitHub")]
FOOTER = [("contents.html", "Contents"), ("design.html", "Design"), ("roadmap.html", "Roadmap"),
          ("checks.html", "Build and checks"), ("related.html", "Related work"), ("imprint.html", "Imprint")]


@dataclass
class Page:
    """A page of the site. Links in `body` are relative to the root of the site, or paths of the repository."""
    path: str  # of the output, such as `topics/index.html`
    title: str
    description: str  # one sentence
    body: str  # HTML, inside `<main>`
    parent: str = "index.html"  # the path of the parent in the breadcrumb; empty for the start page
    label: str = ""  # the name in the breadcrumb, if not the title
    source: str = ""  # a path of the repository; links to it go to this page


def url(path: str) -> str:
    """The public address of a page."""
    return SITE + re.sub(r"(^|/)index\.html$", r"\1", path)


def relativize(href: str, page: str, absolute: bool = False) -> str:
    """Turn a path from the root of the site into a link from `page`."""
    if re.match(r"^[a-z][a-z0-9+.-]*:|^[#/]", href, re.I):
        return href
    if absolute:
        return "/" + href
    path, hash_, anchor = href.partition("#")
    out = posixpath.relpath(path, posixpath.dirname(page) or ".")
    if path.endswith("/"):
        out += "/"
    return out + hash_ + anchor


def map_links(document: str, change) -> str:
    """Apply `change` to every `href` and `src` of the tags of a page, except the canonical address."""
    attribute = re.compile(r'(\s(?:href|src)=)"([^"]*)"')
    return re.sub(
        r"<[a-zA-Z][^<>]*>",
        lambda tag: attribute.sub(
            lambda m: f'{m.group(1)}"{html.escape(change(html.unescape(m.group(2))))}"', tag.group())
        if 'rel="canonical"' not in tag.group() else tag.group(),
        document)


def ancestors(page: Page, pages: dict[str, Page]) -> list[Page]:
    """The pages above `page`, from the start page down."""
    out: list[Page] = []
    path = page.parent
    while path:
        if path not in pages or any(p.path == path for p in out):
            raise SystemExit(f"{page.path}: the parent {path} is no page, or the parents form a circle")
        out.insert(0, pages[path])
        path = pages[path].parent
    return out


def document(page: Page, pages: dict[str, Page], *, canonical: bool = True) -> str:
    above = ancestors(page, pages)
    here = {page.path, *(p.path for p in above if p.path != "index.html")}

    def links(entries: list) -> str:
        return " ".join(f'<a href="{href}"{" class=" + chr(34) + "current" + chr(34) if href in here else ""}'
                        f'{" aria-current=" + chr(34) + "page" + chr(34) if href == page.path else ""}>{label}</a>'
                        for href, label in entries)

    crumbs = ""
    if above:
        items = "".join(f'<li><a href="{p.path}">{html.escape(p.label or p.title)}</a></li>' for p in above)
        crumbs = (f'<nav class="breadcrumb" aria-label="Breadcrumb"><ol>{items}<li aria-current="page">'
                  f"{html.escape(page.label or page.title)}</li></ol></nav>\n")
    title = page.title if page.path == "index.html" else f"{page.title} · {NAME}"
    head = [f"<title>{html.escape(title)}</title>",
            f'<meta name="description" content="{html.escape(page.description)}">']
    if canonical:
        head += [f'<link rel="canonical" href="{url(page.path)}">',
                 '<meta property="og:type" content="website">',
                 f'<meta property="og:site_name" content="{NAME}">',
                 f'<meta property="og:title" content="{html.escape(page.title)}">',
                 f'<meta property="og:description" content="{html.escape(page.description)}">',
                 f'<meta property="og:url" content="{url(page.path)}">',
                 f'<meta property="og:image" content="{SITE}preview.png">',
                 '<meta property="og:image:width" content="1200">',
                 '<meta property="og:image:height" content="630">',
                 '<meta name="twitter:card" content="summary_large_image">']
    else:
        head.append('<meta name="robots" content="noindex">')
    head = "\n".join(head)
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
{head}
<link rel="icon" type="image/svg+xml" href="favicon.svg">
<link rel="stylesheet" href="style.css">
</head>
<body>
<a class="skip" href="#content">Skip to content</a>
<header class="site">
  <a class="brand" href="index.html">{NAME}</a>
  <input type="checkbox" id="menu-toggle" class="menu-toggle">
  <label for="menu-toggle" class="menu-label">Menu</label>
  <nav aria-label="Main">{links(NAV)}</nav>
</header>
<main id="content" tabindex="-1">
{crumbs}{page.body}
</main>
<footer>
  <nav aria-label="More">{links(FOOTER)}</nav>
  Generated from the repository <a href="{REPO}">haraldschilly/math-convex-analysis</a>.
  Apache-2.0.
</footer>
</body>
</html>
"""


NOT_FOUND = Page(
    "404.html", "Page not found", "There is no page at this address.",
    "<h1>Page not found</h1>\n<p>There is no page at this address. Try the "
    '<a href="index.html">start page</a>, the <a href="book-index.html">index of cited results</a> '
    'or the <a href="docs/index.html">API documentation</a>.</p>')


def sitemap(pages: dict[str, Page]) -> str:
    urls = "".join(f"<url><loc>{url(path)}</loc></url>\n" for path in sorted(pages))
    return ('<?xml version="1.0" encoding="UTF-8"?>\n'
            f'<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n{urls}</urlset>\n')


ROBOTS = f"User-agent: *\nAllow: /\n\nSitemap: {SITE}sitemap.xml\n"
