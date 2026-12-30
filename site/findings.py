"""The pages of findings, made from `FINDINGS.md`: the list `findings.html` with filters, and one page
`findings/SLUG.html` for every entry of the section "Statements that are false as stated".

`site/build.py` calls `pages(site)`. Every entry is a list item of `FINDINGS.md` that starts with its title in bold;
the title gives the anchor (`book_index.slug`) and the rows of the index of cited results. What follows the title
up to the first blank line is the summary of an entry that is divided into labelled parts, `**Printed.**`,
`**Problem.**`, `**Correct.**`, `**Scope.**`, `**Literature.**`, `**Lean:**` and `**Note:**`; of the other
entries the first sentence is.
"""

import html
import re
from dataclasses import dataclass
from pathlib import Path

import book_index
from shell import Page

ROOT = Path(__file__).resolve().parent.parent

# section of `FINDINGS.md`: (value in the address, name)
KINDS = {"Statements that are false as stated": ("false", "False as stated"),
         "Statements that need their context": ("context", "Needs its context"),
         "Gaps and slips in proofs": ("gap", "Gap or slip"),
         "Weaker hypotheses than in the source": ("weaker", "Weaker hypotheses")}
OWN_PAGES = "false"  # the kind whose entries have a page of their own
FIGURES = {  # the pages that have a picture (`site/figures`): slug of the page: name of the figure
    "horst-tuy-theorem-i-1": "horst-tuy",
    "nocedal-wright-theorem-3-6": "armijo",
    "nesterov-theorem-1-3-4": "barrier",
}
HEADINGS = {"Printed": "What is printed", "Problem": "What is wrong", "Correct": "What is true",
            "Scope": "What is affected", "Literature": "Literature", "Lean": "All Lean declarations",
            "Note": "Note"}
LABEL = re.compile(rf"\*\*({'|'.join(HEADINGS)})[.:]\*\*\s*")
STATEMENTS = 2  # how many Lean statements the page of an entry shows
LENGTH = 260  # of a summary on the list
SHORT = 45
OTHER = "other"  # the source of an entry that names no work


@dataclass
class Entry:
    kind: str  # a value of `KINDS`
    title: str  # Markdown, as in `FINDINGS.md`
    text: str  # Markdown of the list item, without its marker and indentation
    sources: list  # keys of `docs/references.bib`
    anchor: str

    @property
    def path(self) -> str:
        return f"findings/{self.anchor.removeprefix('f-')}.html"

    @property
    def parts(self) -> dict[str, str]:
        """The labelled parts, and under `""` what comes before the first label."""
        pieces = LABEL.split(self.text)
        out = {"": pieces[0].strip()}
        for label, body in zip(pieces[1::2], pieces[2::2]):
            out[label] = body.strip()
        return out


def source_names() -> dict[str, str]:
    """The name under which each work appears, from the names that `book_index` knows."""
    out: dict[str, str] = {}
    for name, key in book_index.AUTHORS.items():
        short = re.sub(r" \d{4}$", "", name)
        out.setdefault(key, short)
    out[OTHER] = "No single work"
    return out


def sources(title: str, rest: str) -> list[str]:
    """The works that an entry is about: those named in its title, else in the parenthesis after it, else in its
    first sentence; `OTHER` if none is named."""
    def named(text: str) -> list[str]:
        found = [(m.start(), key) for name, key in book_index.AUTHORS.items()
                 for m in re.finditer(rf"(?<![\w–]){re.escape(name)}(?![\w–])", text)]
        return list(dict.fromkeys(key for _, key in sorted(found)))

    flat = " ".join(rest.split())
    return (named(title) or named(flat[:parenthesis_end(flat)])
            or named(" ".join(book_index.sentences(flat)[:1])) or [OTHER])


def parenthesis_end(rest: str) -> int:
    """Where the parenthesis ends that follows the title, perhaps after a few words; 0 if there is none."""
    opening = re.match(r"[^(:`.]{0,60}\(", rest)
    if not opening:
        return 0
    depth = 0
    for i in range(opening.end() - 1, len(rest)):
        depth += {"(": 1, ")": -1}.get(rest[i], 0)
        if depth == 0:
            return i + 1
    return 0


def entries(text: str) -> list[Entry]:
    out, kind = [], ""
    for block in re.split(r"(?m)^(?=- \*\*|## )", text):
        if block.startswith("## "):
            kind = next((k for head, (k, _) in KINDS.items() if block[3:].startswith(head)), "")
        elif kind and block.startswith("- **"):
            item = re.sub(r"(?m)^  ", "", block[2:]).strip()
            m = re.match(r"\*\*(.*?)\*\*", item, re.S)
            title = " ".join(m.group(1).split())
            out.append(Entry(kind, title, item, sources(title, item[m.end():]), book_index.slug(title)))
    return out


def clip(text: str) -> str:
    """Cut a long summary between words, not inside code."""
    if len(text) <= LENGTH:
        return text
    out = ""
    for token in re.findall(r"(?:`[^`]*`|[^\s`])+", text):
        if out and len(out) + len(token) > LENGTH:
            break
        out += f" {token}" if out else token
    return out.rstrip(",;:") + " …"


def summary(entry: Entry) -> str:
    """One line of Markdown on what is wrong or gained, a continuation of the title."""
    lead = " ".join(entry.parts[""].split())
    rest = lead[lead.index("**", 2) + 2:]
    rest = rest[parenthesis_end(rest):].lstrip(" :,.")
    if not LABEL.search(entry.text):
        first, *more = book_index.sentences(re.split(r"\s*Lean: \[|: - ", rest)[0])
        # "the statement is correct." says nothing without the sentence after it
        # nor does a bare quotation
        short = len(first) < SHORT or first.rstrip(".").endswith('"')
        rest = " ".join([first, *more[:1]]) if short else first
    return clip(rest)


def capitalized(text: str) -> str:
    """With a capital first letter if it begins with a plain word, not with code or a symbol."""
    return text[0].upper() + text[1:] if re.match(r"(?:[a-z]{2,}|a)(?=[ ,:])", text) else text


def plain(markdown: str) -> str:
    """Markdown without the signs of code, emphasis and links, for titles and descriptions."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", markdown)
    return re.sub(r"`|(?<!\w)\*|\*(?!\w)", "", text)


def inline(site, markdown: str) -> str:
    return re.sub(r"^<p>|</p>$", "", site.markdown(markdown, link=False).strip())


def lean_names(site, entry: Entry) -> list[str]:
    """The declarations that the entry links, in its order."""
    found = re.findall(r"\]\(ConvexAnalysis/[\w/]+\.lean#([^)\s]+)\)", entry.text)
    return [name for name in dict.fromkeys(found) if site.names.resolve(name)]


def rows(site, entry: Entry) -> list[tuple[str, str]]:
    """The rows of the index of cited results that the entry is about, as `(label, address)`."""
    out = {}
    for section, title, after in book_index.finding_titles(f"## Statements that are false as stated\n\n"
                                                           f"- {entry.text}\n"):
        key, _, results = book_index.finding_results(title, after) or ("", "", [])
        wanted = {(loc.kind, n) for loc in results for n in book_index.expand(loc.number)}
        for kind, number, place in site.index.get(key, {}):
            if any((kind, n) in wanted for n in book_index.expand(number)):
                label = f"{source_names().get(key, key)}, {kind} {number}"
                out[f"book-index.html#{book_index.row_anchor(key, kind, number, place)}"] = label
    return [(label, address) for address, label in out.items()]


def chips(entry: Entry) -> str:
    names = source_names()
    kind = next(name for k, name in KINDS.values() if k == entry.kind)
    works = "".join(f'<a class="chip" href="findings.html#source={key}">{html.escape(names[key])}</a>'
                    for key in entry.sources)
    return f'<p class="chips"><a class="chip {entry.kind}" href="findings.html#kind={entry.kind}">{kind}</a>{works}</p>'


def card(site, entry: Entry) -> str:
    body = site.markdown(entry.text, link=False)
    own = f' <a class="own" href="{entry.path}">Page of this finding</a>' if entry.kind == OWN_PAGES else ""
    anchor = entry.anchor
    return (f'<article class="finding" id="{anchor}" data-kind="{entry.kind}" '
            f'data-sources="{" ".join(entry.sources)}">'
            f'<h3>{inline(site, entry.title)} <a class="permalink" href="#{anchor}" '
            f'aria-label="Permalink">#</a></h3>{chips(entry)}'
            f'<p>{inline(site, capitalized(summary(entry)))}</p>'
            f'<details class="fold"><summary>Full entry</summary>{body}</details>{own}</article>')


def controls(found: list[Entry]) -> str:
    names = source_names()
    count = {key: sum(key in e.sources for e in found) for key in names}
    works = "".join(f'<option value="{key}">{html.escape(names[key])} ({count[key]})</option>'
                    for key in sorted(names, key=lambda k: (-count[k], names[k])) if count[key])
    kinds = "".join(f'<option value="{k}">{name} ({sum(e.kind == k for e in found)})</option>'
                    for k, name in KINDS.values())
    # targets for the addresses with a filter, such as `findings.html#source=Beck`
    targets = "".join(f'<span id="source={key}"></span>' for key in names if count[key])
    targets += "".join(f'<span id="kind={k}"></span>' for k, _ in KINDS.values())
    return (targets + '<div class="finding-filter" hidden>'
            f'<label>Source <select id="source"><option value="">all</option>{works}</select></label> '
            f'<label>Kind <select id="kind"><option value="">all</option>{kinds}</select></label> '
            '<label>Text <input type="search" id="q" autocomplete="off" spellcheck="false"></label> '
            f'<span id="finding-count" role="status">{len(found)} entries</span></div>')


# The page is complete without the script, which shows the filters and opens the entry that a link points to.
SCRIPT = r"""<script>
(() => {
  const box = document.querySelector(".finding-filter"), count = document.getElementById("finding-count");
  const fields = ["source", "kind", "q"].map(name => [name, document.getElementById(name)]);
  const [source, kind, q] = fields.map(f => f[1]);
  const all = [...document.querySelectorAll("article.finding")].map(el => ({el, text: el.textContent.toLowerCase()}));
  const filter = () => {
    const words = q.value.toLowerCase().split(/\s+/).filter(Boolean);
    let shown = 0;
    for (const {el, text} of all) {
      el.hidden = !((!source.value || el.dataset.sources.split(" ").includes(source.value))
        && (!kind.value || el.dataset.kind === kind.value) && words.every(w => text.includes(w)));
      shown += !el.hidden;
    }
    for (const s of document.querySelectorAll("section.kind"))
      s.hidden = !s.querySelector("article.finding:not([hidden])");
    count.textContent = `${shown} of ${all.length} entries`;
  };
  // the address holds either a filter, `#source=Beck&kind=false`, or the anchor of an entry
  const save = () => {
    const state = new URLSearchParams(fields.filter(f => f[1].value).map(([n, f]) => [n, f.value])).toString();
    history.replaceState(null, "", location.pathname + location.search + (state ? "#" + state : ""));
  };
  const reveal = () => {
    const hash = location.hash.slice(1);
    if (!hash || hash.includes("=")) {
      const state = new URLSearchParams(hash);
      for (const [name, field] of fields) field.value = state.get(name) || "";
      filter();
      if (hash) box.scrollIntoView();
      return;
    }
    const target = document.getElementById(decodeURIComponent(hash));
    if (!target) return;
    if (target.closest("[hidden]")) { for (const [, f] of fields) f.value = ""; filter(); }
    if (target.matches("article.finding")) target.querySelector("details").open = true;
    target.scrollIntoView();
  };
  box.hidden = false;
  for (const [, field] of fields) field.addEventListener("input", () => { filter(); save(); });
  window.addEventListener("hashchange", reveal);
  reveal();
})();
</script>
"""


def list_page(site, text: str, found: list[Entry]) -> str:
    intro, *sections = re.split(r"(?m)^(?=## )", text)
    out = [site.markdown(intro, link=False), controls(found)]
    for section in sections:
        head, _, body = section.partition("\n")
        kind = next((k for h, (k, _) in KINDS.items() if head[3:].startswith(h)), "")
        lead = body.split("\n- **")[0].strip()
        lead = "" if lead.startswith("- **") else lead
        cards = "".join(card(site, e) for e in found if e.kind == kind)
        out.append(f'<section class="kind">{site.markdown(f"{head}{chr(10)}{chr(10)}{lead}", link=False)}'
                   f"{cards}</section>")
    return "\n".join(out) + SCRIPT


def entry_page(site, entry: Entry, before: Entry | None, after: Entry | None) -> Page:
    parts = entry.parts
    body = [f"<article class=\"finding-page\"><h1>{inline(site, entry.title)}</h1>", chips(entry),
            site.markdown(parts.pop(""), link=False)]
    if figure := FIGURES.get(entry.path.removeprefix("findings/").removesuffix(".html")):
        body.append(site.markdown(f"{{{{figure: {figure}}}}}", link=False))
    names = lean_names(site, entry)[:STATEMENTS]
    for label, heading in HEADINGS.items():
        if label == "Lean" and names:
            body.append("<h2>Lean statements</h2>" +
                        "".join(site.markdown(f"{{{{statement: {name}, variables}}}}", link=False) for name in names))
        if label in parts:
            body.append(f"<h2>{heading}</h2>{site.markdown(parts[label], link=False)}")
    links = [f'<a href="findings.html#{entry.anchor}">In the list of findings</a>']
    links += [f'<a href="{html.escape(address)}">Index of cited results: {html.escape(label)}</a>'
              for label, address in rows(site, entry)]
    body.append(f'<h2>See also</h2><ul>{"".join(f"<li>{x}</li>" for x in links)}</ul>')
    turns = "".join(f'<a href="{e.path}" rel="{rel}">{word}: {html.escape(plain(e.title))}</a>'
                    for e, rel, word in ((before, "prev", "Previous"), (after, "next", "Next")) if e)
    body.append(f'<nav class="turn" aria-label="Other findings">{turns}</nav></article>')
    title = plain(entry.title)
    return Page(entry.path, title, f"{title}: {plain(summary(entry))}", "\n".join(body),
                parent="findings.html")


def pages(site) -> list[Page]:
    text = (ROOT / "FINDINGS.md").read_text(encoding="utf-8")
    found = entries(text)
    own = [e for e in found if e.kind == OWN_PAGES]
    out = [Page("findings.html", "Findings",
                "Statements in the literature that are false as stated, gaps in proofs, and results with weaker "
                "hypotheses, with their Lean statements.", list_page(site, text, found))]
    out += [entry_page(site, e, own[i - 1] if i else None, own[i + 1] if i + 1 < len(own) else None)
            for i, e in enumerate(own)]
    return out
