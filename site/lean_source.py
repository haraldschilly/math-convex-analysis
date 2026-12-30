"""Read statements from the `.lean` sources, resolve names of declarations, and highlight Lean code.

A page shows a statement with `{{statement: NAME}}`; the text is copied from the source, from the
keyword (`theorem`, `def`, ...) up to the `:=` or `where` of the proof or definition. The extractor is
not a parser of Lean: it follows `namespace`, `section`, `end` and `variable`, which the sources write at
the start of a line. `site/test_lean_source.py` tests it.
"""

import html
import re
from dataclasses import dataclass, field
from pathlib import Path

from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import get_lexer_by_name

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "ConvexAnalysis."

KEYWORDS = r"theorem|lemma|def|abbrev|structure|class\s+inductive|class|inductive|instance"
MODIFIERS = r"(?:(?:public|protected|private|noncomputable|nonrec|partial|unsafe|local|scoped|meta)\s+)*"
COMMAND = re.compile(rf"{MODIFIERS}(?P<kw>{KEYWORDS}|namespace|section|end|variable|omit|include|mutual)(?![\w'.])")


def mask(source: str) -> str:
    """The source with comments and strings replaced by blanks, of the same length and with the same lines."""
    out = list(source)
    i, n, depth = 0, len(source), 0
    start = 0
    while i < n:
        pair = source[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
                if not depth:
                    _blank(out, start, i)
            else:
                i += 1
        elif pair == "/-":
            start, depth = i, 1
            i += 2
        elif pair == "--":
            j = source.find("\n", i)
            j = n if j < 0 else j
            _blank(out, i, j)
            i = j
        elif source[i] == '"':
            j = i + 1
            while j < n and source[j] != '"':
                j += 2 if source[j] == "\\" else 1
            _blank(out, i + 1, min(j, n))
            i = j + 1
        else:
            i += 1
    if depth:
        _blank(out, start, n)
    return "".join(out)


def _blank(out: list, a: int, b: int) -> None:
    for k in range(a, b):
        if out[k] != "\n":
            out[k] = " "


@dataclass
class Declaration:
    name: str
    signature: str
    variables: list = field(default_factory=list)  # `variable`, `omit` and `include` commands in scope


def _skip_attributes(masked: str, i: int) -> int:
    """The position after the attributes `@[...]` that start at `i`, and the blanks after them."""
    while masked.startswith("@[", i):
        depth = 0
        i += 1  # at the `[`
        while i < len(masked):
            depth += {"[": 1, "]": -1}.get(masked[i], 0)
            i += 1
            if not depth:
                break
        while i < len(masked) and masked[i] in " \t\n":
            i += 1
    return i


def _commands(masked: str) -> list[tuple[int, int, re.Match | None]]:
    """The places where a line without indentation starts: `(line start, start of the keyword, match)`."""
    out = []
    skip = 0
    for line in re.finditer(r"^(?=\S)", masked, re.M):
        i = line.start()
        if i < skip:
            continue
        j = _skip_attributes(masked, i)
        skip = j
        out.append((i, j, COMMAND.match(masked, j)))
    return out


def signature_end(masked: str, start: int, limit: int) -> int:
    """Where the statement that starts at `start` ends: the first `:=`, `where` or `|` outside all brackets
    that does not belong to a `let` or `have` of the statement, or `limit`."""
    depth = lets = 0
    token = re.compile(r"[(\[{⟨⦃]|[)\]}⟩⦄]|:=|(?<![\w'.])(?:where|let|letI|have|haveI)(?![\w'])|^[ \t]*\|", re.M)
    for m in token.finditer(masked, start, limit):
        t = m.group().strip()
        if t in "([{⟨⦃":
            depth += 1
        elif t in ")]}⟩⦄":
            depth -= 1
        elif depth:
            continue
        elif t == ":=":
            if not lets:
                return m.start()
            lets -= 1
        elif t in ("let", "letI", "have", "haveI"):
            lets += 1
        elif t == "where" or (t == "|" and m.group().startswith((" ", "\t", "|"))):
            return m.start()
    return limit


def declarations(source: str) -> dict[str, Declaration]:
    """The named declarations of a file, by their full names."""
    masked = mask(source)
    commands = _commands(masked)
    out: dict[str, Declaration] = {}
    # each scope: [name component or None, variables]
    scopes: list[list] = [[None, []]]
    pending: list[str] = []  # commands that hold for the next declaration only: `variable ... in`
    for k, (line, at, m) in enumerate(commands):
        limit = commands[k + 1][0] if k + 1 < len(commands) else len(source)
        if m is None:
            text = masked[at:limit].strip()
            if not text.startswith(("open", "set_option", "universe", "attribute")):
                pending = []
            continue
        kw = m.group("kw").split()[0]
        if kw in ("namespace", "section"):
            words = masked[m.end():limit].split("\n")[0].split()
            names = words[0].split(".") if words else [None]
            for name in names:
                scopes.append([name if kw == "namespace" else None, [], name])
        elif kw == "mutual":
            scopes.append([None, [], None])
        elif kw == "end":
            words = masked[m.end():limit].split("\n")[0].split()
            for _ in range(len(words[0].split(".")) if words else 1):
                if len(scopes) > 1:
                    scopes.pop()
        elif kw in ("variable", "omit", "include"):
            body = source[at:limit]
            body = body[:len(masked[at:limit].rstrip())]
            if re.search(r"(?<![\w'])in$", body):
                pending.append(body)
            else:
                scopes[-1][1].append(body)
        else:
            rest = masked[m.end():limit]
            named = re.match(r"\s*(?:\(priority\s*:=[^)]*\)\s*)?([^\s({\[:⦃]+)", rest)
            context, pending = pending, []
            if not named:
                continue
            name = re.sub(r"\.\{.*$", "", source[m.end() + named.start(1):m.end() + named.end(1)])
            if kw == "instance" and name == "where":
                continue
            if name.startswith("_root_."):
                full = name.removeprefix("_root_.")
            else:
                full = ".".join([s[0] for s in scopes if s[0]] + [name])
            if kw in ("structure", "class", "inductive"):
                end = limit
            else:
                end = signature_end(masked, m.end() + named.end(1), limit)
            # without the comments and blank lines at the end
            end = at + len(masked[at:end].rstrip())
            variables = [v for s in scopes for v in s[1]] + context
            out[full] = Declaration(full, source[at:end].rstrip(), variables)
    return out


class Names:
    """The declarations and modules of the library, to look up what a page names."""

    def __init__(self, entries: list[dict], modules: list[str]) -> None:
        self.entries = entries
        self.module_of = {e["name"]: e["module"] for e in entries}
        self.modules = set(modules)
        self._sources: dict[str, dict[str, Declaration]] = {}

    def resolve(self, word: str) -> str | None:
        """The full name of a declaration, given with or without `ConvexAnalysis.`; `None` if there is no
        such declaration or if the short form fits two."""
        if word.startswith(PREFIX):
            return word if word in self.module_of else None
        fits = [n for n in (word, PREFIX + word) if n in self.module_of]
        return fits[0] if len(fits) == 1 else None

    def statement(self, word: str) -> tuple[str, Declaration]:
        full = self.resolve(word)
        if full is None:
            raise ValueError(f"no declaration {word}, or the name is ambiguous")
        module = self.module_of[full]
        if module not in self._sources:
            path = ROOT / (module.replace(".", "/") + ".lean")
            self._sources[module] = declarations(path.read_text(encoding="utf-8"))
        if full not in self._sources[module]:
            raise ValueError(f"{full}: no statement found in the source of {module}")
        return full, self._sources[module][full]


def library_modules() -> list[str]:
    text = (ROOT / "ConvexAnalysis.lean").read_text(encoding="utf-8")
    return re.findall(r"^(?:public )?import (ConvexAnalysis\.[\w.]+)", text, re.M)


LEXER = get_lexer_by_name("lean4", stripnl=False)
FORMATTER = HtmlFormatter(nowrap=True)


def highlight_lean(code: str) -> str:
    """The code as HTML with the classes of Pygments, without the `<pre>`."""
    return highlight(code, LEXER, FORMATTER).rstrip("\n")


def highlight_blocks(body: str) -> str:
    """Highlight the fenced `lean` blocks of a converted page."""
    return re.sub(
        r'<pre><code class="language-lean4?">(.*?)</code></pre>',
        lambda m: f'<pre class="highlight"><code>{highlight_lean(html.unescape(m.group(1)))}\n</code></pre>',
        body, flags=re.S)
