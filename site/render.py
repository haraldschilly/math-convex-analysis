"""Convert the Markdown of a page to HTML: lists as GitHub reads them, maths, highlighted Lean,
links of declaration names and the directives `{{...}}`.

Links are left as the sources write them; `build.py` rewrites them all at the end.
"""

import html
import re

import markdown

import figures
import lean_source
import mathml

# a part of a Markdown file that the website leaves out, because it has the same links elsewhere
OMITTED = re.compile(r"^<!-- website: omit -->\n.*?^<!-- website: end -->\n", re.S | re.M)
# code, which keeps `$` and `{{`, and the things that are replaced before Markdown sees them
TOKEN = re.compile(
    r"(?P<fence>^[ \t]*(?P<marks>```+|~~~+)[^\n]*\n.*?^[ \t]*(?P=marks)[ \t]*$)"
    r"|(?P<span>(?<!`)(?P<ticks>`+)(?!`)(?:(?!\n[ \t]*\n).)*?(?<!`)(?P=ticks)(?!`))"
    r"|(?P<dollar>\\\$)"
    r"|(?P<display>\$\$(?P<dtex>(?:(?!\n[ \t]*\n).)+?)\$\$)"
    r"|(?P<inline>(?<!\$)\$(?![\s$])(?P<itex>(?:\\.|[^$\\\n]|\n(?![ \t]*\n))+?)(?<![\s\\])\$(?![\d$]))"
    r"|(?P<directive>\{\{\s*(?P<what>[^{}]*?)\s*\}\})",
    re.M | re.S)
SLOT = re.compile(r"xxslot(\d+)xx")
LIST_ITEM = re.compile(r"^ {0,3}(?:[-*+]|\d+\.) ")
# Sections of process history: shown collapsed on the website.
COLLAPSED = ("Reviews",)


class Slots:
    """The maths and the directives of a page, taken out while Markdown converts the rest."""

    def __init__(self, names: lean_source.Names, counts: dict) -> None:
        self.names, self.counts = names, counts
        self.items: list[tuple[str, str, bool]] = []  # HTML, source, whether it replaces its paragraph

    def put(self, value: str, source: str, block: bool = False) -> str:
        self.items.append((value, source, block))
        return f"xxslot{len(self.items) - 1}xx"

    def directive(self, what: str, source: str) -> str:
        kind, _, arg = what.partition(":")
        arg = arg.strip()
        if kind == "count":
            if arg not in self.counts:
                raise ValueError(f"{source}: the counts are {', '.join(self.counts)}")
            return self.put(f"{self.counts[arg]:,}", source)
        if kind == "statement":
            name, _, option = (s.strip() for s in arg.partition(","))
            if option not in ("", "variables"):
                raise ValueError(f"{source}: the only option is `variables`")
            return self.put(statement(self.names, name, option == "variables"), source, block=True)
        if kind == "figure":
            return self.put(figures.html(arg), source, block=True)
        raise ValueError(f"unknown directive {source}")

    def extract(self, text: str) -> str:
        outside: list[str] = []

        def replace(m: re.Match) -> str:
            if m.group("fence") or m.group("span"):
                return m.group()
            if m.group("dollar"):
                return self.put("$", m.group())
            if m.group("display") or m.group("inline"):
                display = m.group("display") is not None
                return self.put(mathml.to_mathml(m.group("dtex" if display else "itex"), display), m.group())
            line = text[text.rfind("\n", 0, m.start()) + 1:m.start()]
            after = text[m.end():].split("\n", 1)[0]
            slot = self.directive(m.group("what"), m.group())
            if self.items[-1][2]:
                if line.strip() or after.strip():
                    raise ValueError(f"{m.group()} must stand on a line of its own")
                return f"\n{slot}\n"
            return slot

        out = TOKEN.sub(replace, text)
        outside = TOKEN.sub(lambda m: "" if m.group("fence") or m.group("span") else m.group(), out)
        for sign in ("$", "{{"):
            if sign in outside:
                at = outside.index(sign)
                raise ValueError(f"a {sign} without its partner near {outside[max(0, at - 40):at + 40]!r}")
        return out

    def source(self, text: str) -> str:
        return SLOT.sub(lambda m: self.items[int(m.group(1))][1], text)

    def fill(self, body: str) -> str:
        for i, (value, source, block) in enumerate(self.items):
            slot = f"xxslot{i}xx"
            if block:
                if f"<p>{slot}</p>" not in body:
                    raise ValueError(f"{source} must be a paragraph of its own, not in a list or table")
                body = body.replace(f"<p>{slot}</p>", value)
            else:
                body = body.replace(slot, value)
        return body


def statement(names: lean_source.Names, name: str, variables: bool) -> str:
    """The statement of a declaration as the source has it, with links to the API page and the map."""
    full, decl = names.statement(name)
    module = names.module_of[full]
    context = ""
    if variables and decl.variables:
        code = lean_source.highlight_lean("\n".join(decl.variables))
        context = f'<p class="context-label">Variables in scope</p><pre class="highlight context"><code>{code}</code></pre>'
    api = f"docs/{module.replace('.', '/')}.html#{full}"
    return (f'<figure class="statement">{context}<pre class="highlight"><code>'
            f'{lean_source.highlight_lean(decl.signature)}</code></pre><figcaption><code>{breakable(full)}</code> '
            f'<a href="{html.escape(api)}">API documentation</a> <a href="leanviz/#/d/{html.escape(full)}">'
            f"declaration map</a></figcaption></figure>")


def breakable(name: str) -> str:
    """A long name with places where a line may break."""
    return re.sub(r"([_.])(?=.)", r"\1<wbr>", html.escape(name))


def link_names(body: str, names: lean_source.Names) -> str:
    """Link the names of declarations and modules in backticks to their API pages.

    Fails if a name that starts with `ConvexAnalysis.` is neither.
    """
    def check(content: str) -> None:
        for word in re.findall(r"(?<![\w./])ConvexAnalysis\.[^\s`()\[\]{},:;]+", content):
            word = word.rstrip(".")
            if word not in names.modules and word not in names.module_of and not word.endswith(".lean"):
                raise ValueError(f"no declaration or module {word}")

    def one(m: re.Match) -> str:
        if m.group("skip"):
            for content in re.findall(r"<code>([^<]*)</code>", m.group("skip")):
                if m.group("skip").startswith("<a"):
                    check(html.unescape(content))
            return m.group()
        word = html.unescape(m.group("code"))
        check(word)
        if word in names.modules:
            target = word.replace(".", "/") + ".html"
        elif full := names.resolve(word):
            target = f"{names.module_of[full].replace('.', '/')}.html#{full}"
        else:
            return m.group()
        return f'<a class="decl" href="docs/{html.escape(target)}"><code>{breakable(word)}</code></a>'

    return re.sub(r"(?P<skip><a\b.*?</a>|<pre\b.*?</pre>|<figcaption>.*?</figcaption>)|<code>(?P<code>[^<]*)</code>",
                  one, body, flags=re.S)


def slugify(value: str, separator: str) -> str:
    """The anchor GitHub gives a heading, so that links with anchors work in the repository and on the site."""
    return re.sub(r"[^\w\- ]", "", value.strip().lower()).replace(" ", separator)


def outside_fences(text: str, change) -> str:
    """Apply `change` to every line that is not in a fenced block."""
    out, in_code = [], False
    for line in text.splitlines():
        fence = line.lstrip().startswith("```")
        out.append(line if in_code or fence else change(line))
        in_code ^= fence
    return "\n".join(out) + "\n"


def escape_hashes(text: str) -> str:
    """A line that starts with `#44900` is a heading for Python-Markdown, not for GitHub, which wants a space."""
    return outside_fences(text, lambda line: re.sub(r"^(\s*)(?=#{1,6}[^#\s])", r"\1\\", line))


def separate_lists(text: str) -> str:
    """Insert a blank line before a list that directly follows a paragraph line.

    GitHub renders such a list, Python-Markdown would merge it into the paragraph.
    """
    out: list[str] = []
    in_code = False
    for line in text.splitlines():
        if line.lstrip().startswith("```"):
            in_code = not in_code
        prev = out[-1] if out else ""
        if (not in_code and LIST_ITEM.match(line) and prev.strip()
                and not LIST_ITEM.match(prev) and not prev.startswith(" ")):
            out.append("")
        out.append(line)
    return "\n".join(out) + "\n"


def indent_lists(text: str) -> str:
    """Indent the content of list items by four spaces per level.

    GitHub takes what is indented as far as the text of an item as a part of the item, Python-Markdown only what is
    indented by four spaces: a second paragraph indented by two would end the list.
    """
    out: list[str] = []
    columns: list[int] = []  # for each open item the column where its text starts
    in_code = blank = later = False  # `later`: in a paragraph of an item after its first
    for line in text.splitlines():
        content = line.lstrip()
        indent = len(line) - len(content)
        marker = re.match(r"(?:[-*+]|\d+\.) +", content)
        if not content:
            blank = True
            out.append("")
            continue
        if not in_code and (blank or marker or not indent and content.startswith(("#", "```"))):
            while columns and indent < columns[-1]:
                columns.pop()
        depth = len(columns)
        if in_code or content.startswith("```"):
            out.append("    " * depth + line[min(indent, columns[-1] if columns else 0):])
            in_code ^= content.startswith("```")
        elif marker:
            if later and not blank:
                out.append("")
            out.append("    " * depth + content)
            columns.append(indent + marker.end())
            later = False
        else:
            later = later or blank
            if not depth:
                out.append(line)
            else:
                out.append(("    " * depth if later else "    " * (depth - 1) + "  ") + content)
        blank = False
    return "\n".join(out) + "\n"


def mark_tasks(body: str) -> str:
    """Turn the status markers `[x]`, `[~]`, `[ ]` at the start of list items into classes."""
    classes = {"x": "done", "~": "partial", " ": "open"}
    return re.sub(
        r"<li>(\s*<p>)?\[([x~ ])\] ?",
        lambda m: f'<li class="task {classes[m.group(2)]}">{m.group(1) or ""}', body)


def collapse_sections(body: str) -> str:
    """Wrap the sections listed in `COLLAPSED` in a `<details>` element."""
    parts = re.split(r"(?=<h2[ >])", body)
    out = []
    for part in parts:
        m = re.match(r"<h2([^>]*)>(.*?)</h2>(.*)", part, re.S)
        if m and any(re.sub(r"<[^>]+>", "", m.group(2)).startswith(t) for t in COLLAPSED):
            out.append(f"<details><summary><h2{m.group(1)}>{m.group(2)}</h2></summary>"
                       f"{m.group(3)}</details>")
        else:
            out.append(part)
    return "".join(out)


def render(text: str, names: lean_source.Names, counts: dict, *, link: bool = False, toc: bool = False) -> str:
    """The HTML of a Markdown text. With `link`, names of declarations in backticks become links."""
    slots = Slots(names, counts)
    text = slots.extract(OMITTED.sub("", text))
    text = indent_lists(separate_lists(escape_hashes(text)))
    md = markdown.Markdown(
        extensions=["tables", "fenced_code", "toc", "sane_lists", "attr_list"],
        extension_configs={"toc": {"toc_depth": "2-2",
                                   "slugify": lambda value, sep: slugify(slots.source(value), sep)}})
    body = collapse_sections(mark_tasks(md.convert(text)))
    if toc and md.toc_tokens:
        body = re.sub(r"(</h1>)", lambda m: m.group(1) + '<nav class="toc" aria-label="On this page">'
                      "<p>On this page</p>" + md.toc + "</nav>", body, count=1)
    body = lean_source.highlight_blocks(body)
    if link:
        body = link_names(body, names)
    body = slots.fill(body)
    # wide tables scroll horizontally on small screens
    return body.replace("<table>", '<div class="table-wrap"><table>').replace("</table>", "</table></div>")
