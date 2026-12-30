"""The worked examples of `Examples/` as pages (a generator module of `site/build.py`).

`Examples/NameOfIt.lean` becomes `examples/name-of-it.html`. Nothing is listed by hand: the block comments that
start in the first column become the text (`/-! ... -/` with its headings, `/-- ... -/` in front of its
declaration), everything else is shown as code, in full. The copyright header is not shown; the page links the
file. `site/test_examples.py` checks that every line of code is on its page.

An optional `site/pages/examples/_name-of-it.md` is shown before the text of the file: the problem in typeset
mathematics, the theorem that does the work, what a reader can change. It may start with
`<!-- description: ... -->`, the one-sentence description of the page.

The names of library declarations in the code link to their API pages. Which name an identifier means is not
guessed: it is read from the `.ilean` files that `lake build Examples` writes, so that `open` namespaces, local
names and `h.foo` are resolved as Lean resolved them. Without these files the code has no links.

The order of the pages (previous, next) is the order of the links in `site/pages/examples/index.md`.
"""

import html
import json
import re
import sys
from pathlib import Path

from pygments.token import STANDARD_TYPES

import lean_source
import render
from shell import REPO, Page

ROOT = Path(__file__).resolve().parent.parent
SOURCES = ROOT / "Examples"
TEXTS = ROOT / "site" / "pages" / "examples"
ILEAN = ROOT / ".lake" / "build" / "lib" / "lean" / "Examples"
INDEX = "examples/index.html"


def slug(name: str) -> str:
    """`LinearProgram` -> `linear-program`."""
    return re.sub(r"(?<=[a-z0-9])(?=[A-Z])", "-", name).lower()


def order() -> list[Path]:
    """The files of `Examples/`, in the order of the index, then by name."""
    index = (TEXTS / "index.md").read_text(encoding="utf-8")
    listed = re.findall(r"\]\(Examples/(\w+)\.lean\)", index)
    files = sorted(SOURCES.glob("*.lean"), key=lambda p: (listed.index(p.stem) if p.stem in listed else len(listed),
                                                          p.stem))
    return files


def segments(source: str) -> list[tuple[str, str, int]]:
    """The file cut into `(kind, text, first line)`: kinds are `module` and `doc` (the text of a comment) and
    `code`. The copyright comment at the start is left out."""
    out: list[tuple[str, str, int]] = []
    lines = source.split("\n")
    code: list[str] = []
    start = i = 0

    def flush() -> None:
        first = start
        while code and not code[0].strip():
            code.pop(0)
            first += 1
        while code and not code[-1].strip():
            code.pop()
        if code:
            out.append(("code", "\n".join(code), first))
        code.clear()

    while i < len(lines):
        if not lines[i].startswith("/-"):
            if not code:
                start = i
            code.append(lines[i])
            i += 1
            continue
        depth, j, at = 0, i, 0
        while True:  # to the end of the comment; comments nest
            for m in re.finditer(r"/-|-/", lines[j]):
                depth += 1 if m.group() == "/-" else -1
                if not depth:
                    at = m.end()
                    break
            if not depth:
                break
            j += 1
            if j == len(lines):
                raise ValueError(f"a comment without end at line {i + 1}")
        if lines[j][at:].strip():
            raise ValueError(f"text after the comment that ends at line {j + 1}")
        text = "\n".join(lines[i:j + 1])
        flush()
        kind = "module" if text.startswith("/-!") else "doc" if text.startswith("/--") else ""
        if kind:
            out.append((kind, text[3:-2].strip(), i))
        elif i:
            raise ValueError(f"a plain comment in the first column at line {i + 1}: use `--` or a docstring")
        i = j + 1
    flush()
    return out


def references(stem: str, source: str, names: lean_source.Names) -> list[tuple[int, int, str]] | None:
    """Where the code of an example names a library declaration: `(start, end, full name)`, offsets into the
    file. `None` if Lean has not built the example."""
    path = ILEAN / f"{stem}.ilean"
    if not path.exists():
        return None
    data = json.loads(path.read_text(encoding="utf-8"))
    lines = source.split("\n")
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line) + 1)

    def offset(line: int, column: int) -> int:
        """The columns of an `.ilean` file count UTF-16 code units."""
        units = lines[line].encode("utf-16-le")[:2 * column]
        return offsets[line] + len(units.decode("utf-16-le", errors="ignore"))

    found: dict[int, tuple[int, str]] = {}
    entries = data["references"]  # in turn a name, `[0, module, name]` for a constant, and its places
    if data.get("version") != 6 or len(entries) % 2:
        raise SystemExit(f"{path}: the format of the file changed, adapt site/examples.py")
    for key, value in zip(entries[::2], entries[1::2]):
        if key[0] != 0 or key[2] not in names.module_of:
            continue
        name = key[2]
        for usage in value["usages"]:
            if usage[0] != usage[2] or usage[0] >= len(lines):
                continue
            a, b = offset(usage[0], usage[1]), offset(usage[2], usage[3])
            text = source[a:b]
            last = name.rsplit(".", 1)[-1]
            # the range must still read as the name; notation and a stale file fail this
            if text.rsplit(".", 1)[-1] != last:
                continue
            if not (name == text or name.endswith("." + text)):
                a = b - len(last)  # `h.foo`: link `foo` only
            found[a] = (b, name)
    out, end = [], 0
    for a in sorted(found):
        if a >= end:
            end = found[a][0]
            out.append((a, end, found[a][1]))
    return out


def api(names: lean_source.Names, full: str) -> str:
    return f"docs/{names.module_of[full].replace('.', '/')}.html#{full}"


def highlight(code: str, links: list[tuple[int, int, str]]) -> str:
    """The code as HTML with the classes of Pygments, with `(start, end, address)` as links."""
    opens = {a: href for a, _, href in links}
    closes = {b for _, b, _ in links}
    cuts = sorted(set(opens) | closes)
    out = []
    for start, kind, value in lean_source.LEXER.get_tokens_unprocessed(code):
        while kind not in STANDARD_TYPES:
            kind = kind.parent
        cls = STANDARD_TYPES[kind]
        points = [start, *(c for c in cuts if start < c < start + len(value)), start + len(value)]
        for a, b in zip(points, points[1:]):
            if a in closes:
                out.append("</a>")
            if a in opens:
                out.append(f'<a href="{html.escape(opens[a])}">')
            piece = html.escape(value[a - start:b - start], quote=False)
            out.append(f'<span class="{cls}">{piece}</span>' if cls and cls != "w" else piece)
    if len(code) in closes:
        out.append("</a>")
    return "".join(out)


def declared(source: str) -> set[str]:
    """The names a file declares: in its text they mean its own declarations."""
    return {n.rsplit(".", 1)[-1] for n in lean_source.declarations(source)}


def link_prose(body: str, names: lean_source.Names, local: set[str]) -> str:
    """Link names in backticks of the text of a file, except those that may mean something of the file itself."""
    def one(m: re.Match) -> str:
        if m.group("skip"):
            return m.group()
        word = html.unescape(m.group("code"))
        if word in names.modules:
            return f'<a class="decl" href="docs/{word.replace(".", "/")}.html"><code>{render.breakable(word)}</code></a>'
        full = names.resolve(word)
        if full is None or len(word) < 3 or word in local:
            return m.group()
        return f'<a class="decl" href="{html.escape(api(names, full))}"><code>{render.breakable(word)}</code></a>'

    return re.sub(r"(?P<skip><a\b.*?</a>|<pre\b.*?</pre>)|<code>(?P<code>[^<]*)</code>", one, body, flags=re.S)


def title_of(path: Path) -> str:
    m = re.search(r"^/-!\s*\n# (.+)$", path.read_text(encoding="utf-8"), re.M)
    if not m:
        raise SystemExit(f"Examples/{path.name}: the module docstring must start with `# Title`")
    return m.group(1)


def page(site, path: Path, neighbours: tuple[Path | None, Path | None]) -> Page:
    source = path.read_text(encoding="utf-8")
    name = f"Examples/{path.name}"
    links = references(path.stem, source, site.names)
    if links is None:
        print(f"examples.py: {name} is not built (`lake build Examples`), its code has no links", file=sys.stderr)
        links = []
    lines = source.split("\n")
    local = declared(source)
    title = title_of(path)

    intro, description = "", f"A worked example of the Lean library, compiled with it: {title}."
    text_file = TEXTS / f"_{slug(path.stem)}.md"
    if text_file.exists():
        text = text_file.read_text(encoding="utf-8")
        if m := re.match(r"<!--\s*description:\s*(.*?)\s*-->\n", text):
            description, text = m.group(1), text[m.end():]
        intro = site.markdown(text)

    parts, code_blocks, first = [], [], True
    for kind, text, line in segments(source):
        if kind == "code":
            start = sum(len(x) + 1 for x in lines[:line])
            end = start + len(text)
            here = [(a - start, b - start, api(site.names, n)) for a, b, n in links if start <= a and b <= end]
            here += [(m.start(1), m.end(1), "docs/ConvexAnalysis.html")
                     for m in re.finditer(r"^import (ConvexAnalysis)$", text, re.M)]
            parts.append(f"xxcode{len(code_blocks)}xx")
            code_blocks.append(f'<pre class="highlight"><code>{highlight(text, sorted(here))}\n</code></pre>')
        else:
            if first:  # the title of the module docstring is the title of the page
                text = text.split("\n", 1)[1].strip() if text.startswith("# ") else text
                first = False
            # sections of the file are `###`, on the page they are the level below the title
            parts.append(re.sub(r"^###? ", "## ", text, flags=re.M))
    body = link_prose(site.markdown("\n\n".join(parts), link=False), site.names, local)
    for i, block in enumerate(code_blocks):
        body = body.replace(f"<p>xxcode{i}xx</p>", block)
    if "xxcode" in body:
        raise SystemExit(f"{name}: a block of code did not get its place")

    head = (f"<h1>{html.escape(title)}</h1>\n<p><a href=\"{REPO}/blob/main/{name}\">{name} on GitHub</a>. "
            "Lean compiles this file on every push, and fails on a warning or an incomplete proof. "
            "Names of the library in the code link to their documentation.</p>\n")
    if intro:
        head += intro + '\n<h2 id="the-lean-file">The Lean file</h2>\n'
    previous, following = neighbours
    steps = [f'<a href="{INDEX}">All examples</a>']
    if previous:
        steps.insert(0, f'Previous: <a href="examples/{slug(previous.stem)}.html">{html.escape(title_of(previous))}</a>')
    if following:
        steps.append(f'Next: <a href="examples/{slug(following.stem)}.html">{html.escape(title_of(following))}</a>')
    foot = f'<nav aria-label="Examples"><hr><p>{" · ".join(steps)}</p></nav>'
    return Page(f"examples/{slug(path.stem)}.html", title, description, head + body + foot, INDEX, source=name)


def pages(site) -> list[Page]:
    files = order()
    around = [None, *files, None]
    return [page(site, path, (around[i], around[i + 2])) for i, path in enumerate(files)]
