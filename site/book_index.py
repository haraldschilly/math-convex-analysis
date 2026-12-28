#!/usr/bin/env python3
"""Build the index from results in the literature to Lean names, from the citations in the docstrings.

    lake env lean tools/Docstrings.lean > docstrings.json
    python3 site/book_index.py docstrings.json          # prints the size of the index per work

`site/build.py --docstrings docstrings.json` puts the index on the website as `book-index.html`.

A citation is a link of the form `[BC, Theorem 5.5][BC]`. The part after the key is read by `parse_locator`: results
(theorems, definitions, examples, algorithms, exercises, ...) and numbered formulas go into the index; sections,
chapters and pages do not. For every pair of a result and a declaration the index records

* whether the result is cited in the first sentence of the docstring, which says what is proved, or only later, where
  docstrings compare, describe proofs and give background. A declaration of the second kind is listed under
  "mentioned by";
* a tag, where the words directly before the citation (`TAGS`) or after it (`AFTER`) say how the two are related. No
  tag means only that none of these phrases was found;
* whether the declaration is a definition.

The marks on results come from the entries of `FINDINGS.md`, whose titles name the results they are about.
`unplaced_findings` lists the entries that reach no row; `site/test_book_index.py` fails on one it does not know.
"""

import html
import json
import re
import sys
import unicodedata
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

CITATION = re.compile(r"\[([^\[\]]+)\]\[([A-Za-z0-9]+)\]")

# singular and plural of the words for results, and those that are not indexed
NUMBERED = "Number"  # Ortega and Rheinboldt number the results of a section without a word: `9.3.1`
RESULTS = {"Theorem": "Theorems", "Proposition": "Propositions", "Lemma": "Lemmas", "Corollary": "Corollaries",
           "Definition": "Definitions", "Example": "Examples", "Exercise": "Exercises", "Remark": "Remarks",
           "Algorithm": "Algorithms", "Fact": "Facts", "Procedure": "Procedures", "Framework": "Frameworks",
           "Assumption": "Assumptions", "Condition": "Conditions", "Problem": "Problems", "Model": "Models",
           "Hypothesis": "Hypotheses"}
PLACES = {"Section": "Sections", "Subsection": "Subsections", "Chapter": "Chapters", "Appendix": "Appendices"}
FORMULA = "Formula"
SINGULAR = {w: s for s, p in {**RESULTS, **PLACES}.items() for w in (s, p)}
SINGULAR["E"] = "Exercise"  # Ortega and Rheinboldt number their exercises `E 9.1-4`

_KIND = re.compile(rf"({'|'.join(sorted(SINGULAR, key=len, reverse=True))})\b\s*")
_NUM = r"(?:\d+|[IVXLC]+|[A-Z])(?:\.\d+)*(?:-\d+)?"
_NUMBER = re.compile(rf"({_NUM}(?:–{_NUM})?)\s*")
_FORMULA = re.compile(r"\((\d+(?:\.\d+)*[a-z]?)\)(?:–\((\d+(?:\.\d+)*[a-z]?)\))?\s*")
_LETTER = re.compile(r"\(([A-Z]\.\d+)\)\s*")
_ONEPART = r"\((?:[ivx]+|[a-zA-Z]|\d)\)"
_PART = re.compile(rf"({_ONEPART}(?:–{_ONEPART})?|[a-z]\)|part \d)\s*")
_SKIP = re.compile(r"(?:Step \d+|pp?\. \d+(?:[–-]\d+)?)\s*")
_GLUE = re.compile(r"(?:,|;|⇒|and\b|with\b|in\b)\s*")
_PROOF = re.compile(r"(?:the )?proof of\s*")


@dataclass
class Locator:
    """One result named in a citation: kind, number, the parts named, and whether its proof is meant."""
    kind: str
    number: str
    parts: list = field(default_factory=list)
    proof: bool = False


def parse_locator(text: str) -> tuple[list[Locator], str]:
    """Read the part of a citation after the key; return the results and formulas, and the text not understood."""
    found: list[Locator] = []
    rest, unread = text.strip(), ""
    kind, fresh, proof = None, False, False  # the kind that numbers belong to; `fresh`: it has no number yet
    last = None  # the item that a part belongs to, an entry of `found` or a place
    comma = False
    while rest:
        if m := _GLUE.match(rest):
            comma = comma or m.group().strip() != "⇒"
        elif m := _PROOF.match(rest):
            proof = True
        elif m := _KIND.match(rest):
            kind, fresh = SINGULAR[m.group(1)], True
        elif m := _SKIP.match(rest):
            pass
        elif (m := _FORMULA.match(rest)) and (fresh or comma or last is None or "." in m.group(1)):
            number = m.group(1) + (f"–{m.group(2)}" if m.group(2) else "")
            if kind and (fresh or (last and last.number.startswith("(")
                                   and last.number.count(".") == number.count("."))):
                # books that write `Theorem (5.8.1)`
                last = Locator(kind, f"({number})", proof=proof)
                found.append(last)
            elif "." not in number and last is not None:
                # formulas counted anew in every section, or a formula inside a result: they name the place
                if last.kind in PLACES:
                    found.append(Locator(FORMULA, f"({number})", [f"in {last.kind} {last.number}"]))
                elif last.kind == FORMULA:
                    found.append(Locator(FORMULA, f"({number})", list(last.parts)))
                else:
                    last.parts.append(f"({number})")
            else:
                found.append(Locator(FORMULA, f"({number.replace('–', ')–(')})"))
                last = found[-1] if last is None else last
            fresh = comma = False
        elif m := _LETTER.match(rest):
            where = [f"in {last.kind} {last.number}"] if last and last.kind in PLACES else []
            found.append(Locator(FORMULA, f"({m.group(1)})", where))
            comma = False
        elif last is not None and not fresh and (m := _PART.match(rest)):
            last.parts.append(m.group(1))
            comma = False
        elif kind and (m := _NUMBER.match(rest)):
            last = Locator(kind, m.group(1), proof=proof)
            if kind not in PLACES:
                found.append(last)
            fresh = comma = False
        elif kind is None and (m := re.match(r"(\d+\.\d+\.\d+)$", rest)):
            found.append(Locator(NUMBERED, m.group(1), proof=proof))
        else:
            m = re.match(r"\S+\s*", rest)
            unread += m.group()
        rest = rest[m.end():]
    return found, unread.strip()


# Tags read off the words directly before a citation, the first match wins. Code between the words is ignored:
# `the case `c = 1` of [BC, Theorem 5.5][BC]`. AGENTS.md (Documentation) lists the phrases for authors of docstrings.
COMPARE, PROOF = "for comparison", "used in its proof"
_OF = r"(?:(?:the|its|a|an|this|part|parts|half|step|steps) )*"
TAGS = [
    # before all others: `a special case of the corollary to [A][A]` says that the statement is not the one of the result
    ("corollary", r"\bcorollar(?:y|ies)(?: \d+(?:(?:,| and) \d+)*)? to"),
    ("counterexample", r"\bcounterexamples? to"),
    ("nearby remark", r"\b(?:remarks?|displays?) (?:after|before|following|on)"),
    ("corrected", r"\bcorrected(?: (?:form|version|statement)s? of)?"),
    (PROOF, r"\b(?:proofs?|argument) (?:of|in|after|behind)|\b(?:step|bound|display|identity) in the proof of"),
    ("special case", r"\b(?:special|particular|the|a|interior|polyhedral|smooth) cases? of"),
    ("converse", r"\bconverse (?:of|to)"),
    ("more general", r"\b(?:more general than|generali[sz](?:es|ation of|ing)|extends)"),
    ("sharper", r"\b(?:sharper (?:form|version) of|(?:sharper|stronger) than(?: the (?:statement|bound) of)?"
                r"|sharpen(?:s|ing)|strengthens)"),
    ("variant", r"\b(?:variants?|analogues?|(?<!precise )versions?) of"),
    (COMPARE, r"\b(?:compare(?: with)?|cf\.?|unlike|see(?: also)?|not follow from|differs from)"),
    ("hypotheses or notation", r"\b(?:hypothes[ie]s|settings?|sense|notation|assumptions?|language) of"),
    ("part", r"\b(?:part|half|core|direction|implication|assertion|sentence) of"),
    ("step", r"\bbehind|\b(?:one|key|main|limit|last) step (?:of|from)"),
]
TAGS = [(tag, re.compile(rf"(?:{rx}) {_OF}$", re.I)) for tag, rx in TAGS]
# Tags read off the words directly after a citation.
AFTER = [("counterexample", re.compile(r",? (?:is|are) false as (?:stated|printed)\b|,? fails? as (?:stated|printed)\b")),
         ("corrected", re.compile(r",? corrected\b"))]
MENTION = {COMPARE}  # these are listed under "mentioned by" also from the first sentence
# Later sentences point to other declarations with these words, so they count only in the first sentence.
FIRST_ONLY = {"counterexample", "corrected"}


def sentences(doc: str) -> list[str]:
    """Split a docstring into sentences; a bold heading that is a sentence belongs to the next one."""
    text = re.sub(r"\s+", " ", doc).strip()
    # a period inside a citation, a formula or an abbreviation does not end a sentence
    text = CITATION.sub(lambda m: m.group().replace(". ", ".\u00a0"), text)
    text = re.sub(r"`[^`]*`", lambda m: m.group().replace(". ", ".\u00a0"), text)
    text = re.sub(r"\b(e\.g|i\.e|cf|resp|Math|Program|Thm|Sect|p|pp)\. ", "\\1.\u00a0", text)
    parts = re.split(r"(?<=\.) (?=\S)|(?<=\.\*\*) (?=\S)", text)
    if len(parts) > 1 and re.fullmatch(r"\*\*[^*]*\*\*", parts[0]):
        parts[:2] = [f"{parts[0]} {parts[1]}"]
    return [p.replace("\u00a0", " ") for p in parts]


@dataclass
class Use:
    """A declaration that cites a result."""
    name: str
    module: str
    parts: list
    first: bool  # cited in the first sentence, and not only for comparison
    tags: list
    definition: bool = False


def citations(entry: dict) -> tuple[list[tuple[str, Locator, bool, list[str]]], list[str]]:
    """The results cited in one docstring, as `(key, locator, first, tags)`, and the citations not understood."""
    out, unread = [], []
    for i, sentence in enumerate(sentences(entry["doc"])):
        chain = []  # the tags of the previous citation: `special case of [A][A] and [B][B]`
        end = None
        for m in CITATION.finditer(sentence):
            label, key = m.groups()
            before = re.sub(r"`[^`]*`", " ", sentence[:m.start()]).replace("*", "").replace("(", " ").rstrip() + " "
            before = re.sub(r"\s+", " ", before)
            after = sentence[m.end():].replace("*", "")
            if end is None or not re.fullmatch(r"[\s,]*(?:and|or)?\s*", sentence[end:m.start()]):
                chain = next(([tag] for tag, rx in TAGS if rx.search(before)), [])
            end = m.end()
            if "," not in label:
                continue
            found, bad = parse_locator(label.split(",", 1)[1])
            if bad:
                unread.append(f"{entry['name']}: [{label}][{key}]")
            tags = chain + [tag for tag, rx in AFTER if rx.match(after) and tag not in chain]
            tags = [t for t in tags if i == 0 or t not in FIRST_ONLY]
            for loc in found:
                mine = tags + ([PROOF] if loc.proof and PROOF not in tags else [])
                out.append((key, loc, i == 0 and not MENTION & set(mine), mine))
    return out, unread


def number_key(number: str) -> list:
    """Sort `5.9` before `5.10` and `IV.2` before `IX.1`; lettered appendices come last."""
    roman = {"I": 1, "V": 5, "X": 10, "L": 50, "C": 100}
    out = []
    for piece in re.findall(r"\d+|[A-Za-z]+", number.split("–")[0]):
        if piece.isdigit():
            out.append((0, int(piece), ""))
        elif set(piece) <= set(roman) and piece not in "LC":
            v = [roman[c] for c in piece]
            out.append((0, sum(-a if a < b else a for a, b in zip(v, v[1:] + [0])), ""))
        else:
            out.append((1, 0, piece))
    return out


def build_index(entries: list[dict]) -> tuple[dict, list[str]]:
    """Return `{key: {(kind, number, place): [Use]}}` and the citations not understood."""
    index: dict = defaultdict(lambda: defaultdict(dict))
    unread = []
    for entry in entries:
        found, bad = citations(entry)
        unread += bad
        for key, loc, first, tags in found:
            place = loc.parts[0] if loc.kind == FORMULA and loc.parts else ""
            uses = index[key][(loc.kind, loc.number, place)]
            use = uses.setdefault(entry["name"], Use(
                entry["name"], entry["module"], [], first, [], entry.get("kind") == "def"))
            if first and not use.first:  # what the first sentence says counts
                use.first, use.tags = True, []
            if first == use.first:
                use.tags += [t for t in tags if t not in use.tags]
            use.parts += [p for p in loc.parts if p not in use.parts and not place]
    return {key: {r: list(uses.values()) for r, uses in rows.items()} for key, rows in index.items()}, unread


# ---- FINDINGS.md

AUTHORS = {"Bolte–Pauwels 2021": "BoltePauwels2021", "Bolte–Pauwels": "BoltePauwels2021",
           "Bauschke–Combettes": "BC", "Nocedal–Wright": "NW", "Horst–Tuy": "HT", "Nesterov": "Nesterov",
           "Neumaier": "Neumaier1990", "Beck": "Beck", "Clarke": "Clarke",
           "Gonzaga–Karas–Vanti": "GonzagaKarasVanti2004",
           "Granas–Dugundji": "GranasDugundji2003", "Liu–Nocedal": "LiuNocedal1989", "Rockafellar": "R",
           "Bolte–Nguyen–Peypouquet–Suter 2017": "BolteNguyenPeypouquetSuter2017",
           "Li–Pong 2018": "LiPong2018", "Winston–Kolter 2020": "WinstonKolter2020", "Rockafellar–Wets": "RW",
           "Bolte–Sabach–Teboulle 2014": "BolteSabachTeboulle2014",
           "Attouch–Bolte–Svaiter 2013": "AttouchBolteSvaiter2013"}
SECTIONS = {"Statements that are false as stated": "false as stated",
            "Statements that need their context": "needs its context",
            "Gaps and slips in proofs": "gap or slip",
            "Weaker hypotheses than in the source": "weaker hypotheses here"}


def slug(title: str) -> str:
    """The anchor of an entry of `FINDINGS.md` on the website."""
    return "f-" + re.sub(r"[^a-z0-9]+", "-", title.lower().replace("–", "-")).strip("-")


def expand(number: str) -> list[str]:
    """`5.3.7–5.3.11` as a list of numbers, if only the last component changes."""
    if "–" not in number:
        return [number]
    a, b = (re.fullmatch(r"(.*?)(\d+)", n) for n in number.split("–"))
    if a and b and a.group(1) == b.group(1):
        return [f"{a.group(1)}{i}" for i in range(int(a.group(2)), int(b.group(2)) + 1)]
    return number.split("–")


def finding_titles(text: str) -> list[tuple[str, str, str]]:
    """The entries of `FINDINGS.md`: section, title in bold, and the text up to the end of the parenthesis after it."""
    out, section = [], ""
    for block in re.split(r"\n(?=- \*\*|## )", text):
        block = re.sub(r"\s+", " ", block)
        if block.startswith("## "):
            section = next((s for s in SECTIONS if block[3:].startswith(s)), "")
        elif section and (m := re.match(r"- \*\*(.*?)\*\*([^(]{0,60}\([^)]*(?:\([^)]*\)[^)]*)*\))?", block)):
            out.append((section, m.group(1), m.group(2) or ""))
    return out


def finding_results(title: str, after: str) -> tuple[str, str, list[Locator]] | None:
    """The work, the words before the results ("proof of"), and the results that an entry of `FINDINGS.md` is about.

    An entry names its results in the title (`**Nesterov, Theorem 4.2.4**`) or in the parenthesis after it
    (`**Mirror descent** (Beck, Lemmas 9.14 and 9.25, ...)`). Only what can be read as results is used.
    """
    source = title if any(title.startswith(a + ",") for a in AUTHORS) else after.partition("(")[2]
    author = next((a for a in AUTHORS if source.startswith(a + ",")), None)
    if author is None:
        return None
    source = re.sub(r"^\s*\*[^*]*\*,", "", source[len(author) + 1:])  # the title of a paper
    about = re.match(r"\s*(the remark (?:after|before)|proof of) ", source)
    words = source[about.end():] if about else source
    # read up to the first word that does not belong to a list of results
    words = re.match(rf"(?:\s*(?:{'|'.join(SINGULAR)}|{_NUM}(?:–{_NUM})?|\([^)]*\)|,|and)(?=[\s,;)(]|$))*",
                     words).group()
    return AUTHORS[author], about.group(1) if about else "", parse_locator(words)[0]


def findings(text: str) -> dict:
    """`{(key, kind, number): [(label, anchor)]}` from the titles of the entries."""
    out: dict = defaultdict(list)
    for section, title, after in finding_titles(text):
        key, about, results = finding_results(title, after) or ("", "", [])
        for loc in results:
            parts = f"{' '.join(loc.parts)}: " if loc.parts and loc.kind != FORMULA else ""
            label = (f"{about} it: " if "remark" in about else parts) + SECTIONS[section]
            for number in expand(loc.number):
                mark = (label, slug(title))
                if mark not in out[(key, loc.kind, number)]:
                    out[(key, loc.kind, number)].append(mark)
    return out


def unplaced_findings(text: str, index: dict) -> list[str]:
    """What the titles of `FINDINGS.md` name and no row of the index shows.

    An entry about sections or chapters only is left out, since these are not in the index.
    """
    rows = {(key, kind, n) for key, work in index.items() for kind, number, _ in work for n in expand(number)}
    out = []
    for _, title, after in finding_titles(text):
        key, _, results = finding_results(title, after) or ("", "", [])
        if not results and not re.search(r"\b(?:Section|Chapter)s? ", title + after):
            out.append(title)
        out += [f"{title}: {loc.kind} {n}" for loc in results for n in expand(loc.number)
                if (key, loc.kind, n) not in rows]
    return out


# ---- the works and the page

def works(bib: str) -> dict[str, dict]:
    """`{key: {"book": bool, "text": authors, title, year}}` from `docs/references.bib`."""
    out = {}
    for m in re.finditer(r"@(\w+)\{([^,\s]+),(.*?)\n\}", bib, re.S):
        fields = {k.lower(): re.sub(r"\s+", " ", v) for k, v in re.findall(
            r"^\s*(\w+)\s*=\s*\{(.*?)\}\s*(?=,\s*\n|\Z)", m.group(3), re.M | re.S)}
        clean = {k: clean_name(v) for k, v in fields.items()}
        people = [a.split(",")[0].strip() for a in fields.get("author", "").split(" and ")]
        people = [clean_name(p) for p in people]
        if len(people) > 3:
            people = [people[0] + " et al."]
        out[m.group(2)] = {"book": m.group(1).lower() == "book", "authors": ", ".join(people),
                           "title": clean.get("title", ""), "year": clean.get("year", "")}
    return out


def clean_name(name: str) -> str:
    """Resolve the LaTeX accents in the names and titles of `docs/references.bib`."""
    accents = {"'": "\u0301", "`": "\u0300", '"': "\u0308", "^": "\u0302", "~": "\u0303", "v": "\u030c",
               "c": "\u0327", "H": "\u030b", "u": "\u0306", "=": "\u0304", ".": "\u0307"}
    name = re.sub(r"\\([oOlL])(?![A-Za-z])", lambda m: {"o": "ø", "O": "Ø", "l": "ł", "L": "Ł"}[m.group(1)], name)
    name = re.sub(r"\\(['`\"^~=.]|[vcHu](?=[\s{]))\s*\{?\\?([A-Za-z])\}?",
                  lambda m: unicodedata.normalize("NFC", m.group(2) + accents[m.group(1)]), name)
    name = name.replace("\\alpha", "α").replace("---", "—")
    return re.sub(r"[{}\\$]", "", name)


def api_link(module: str, name: str) -> str:
    """The page of a declaration in the API documentation: the path of the module and `#` with the full name."""
    return f"docs/{module.replace('.', '/')}.html#{name}"


INTRO = """<h1>Index of cited results</h1>
<p><strong>A name listed here cites the result. It may prove a special case, a variant or only a step. No tag means
that the script found no such hint, not that the statement agrees with the book.</strong> Read the docstring and the Lean
statement before you rely on an entry.</p>
<p>This is an index of our formalization, made by a script from the citations in the docstrings, not a table of contents
of the works. Results that no docstring cites are missing; sections and chapters are not listed.</p>
<details class="fold"><summary>How to read a row</summary>
<ul>
<li>The names in the second column cite the result in the first sentence of the docstring, which says what the
declaration states. After "mentioned by" are the names whose docstring cites it later, or only to compare.</li>
<li>Parts such as (ii) follow the name that cites them. <i>def</i> marks definitions and structures.</li>
<li>The other tags repeat the words next to the citation: <i>special case</i>, <i>part</i>, <i>variant</i>, <i>more
general</i>, <i>sharper</i>, <i>converse</i>, <i>corrected</i>; <i>corollary</i> (it states a
corollary that the work gives after the result, without a number or numbered only there, or a case of it); <i>step</i> (a step of the argument or of the algorithm);
<i>used in its proof</i> (the book has the statement or the argument in the proof of the result); <i>hypotheses or
notation</i> (cited only for these); <i>nearby remark</i> (about the text next to the result); <i>for comparison</i>.</li>
<li><i class="counterexample">counterexample</i>: the declaration shows, or belongs to an example that shows, that the
result fails as stated or in the reading that the docstring gives.</li>
<li>The last column links the entries of <a href="findings.html">Findings</a> about the result: statements that are false
as stated, gaps in proofs, and weaker hypotheses here.</li>
</ul></details>
<p class="filter" hidden><label>Filter: <input type="search" id="filter" placeholder="BC 16.3, or prox moreau"
autocomplete="off" spellcheck="false"></label> <span id="filter-count" role="status"></span></p>
"""

# The page is complete without the script, which shows the filter box and opens the folded parts that a link points into.
SCRIPT = r"""<script>
(() => {
  const input = document.getElementById("filter"), count = document.getElementById("filter-count");
  const works = [...document.querySelectorAll("section.work")].map(el => ({el, rows:
    [...el.querySelectorAll("table.index > tbody > tr")].map(
      row => ({row, text: (el.dataset.work + " " + row.textContent).toLowerCase()}))}));
  // a number must match as a whole: 16.3 does not find 16.35
  const test = word => /^[\divxlc]+(\.\d+)+$/.test(word)
    ? (rx => text => rx.test(text))(new RegExp("(^|[^\\w.])" + word.replaceAll(".", "\\.") + "(?!\\w|\\.\\d)"))
    : text => text.includes(word);
  const filter = () => {
    const words = input.value.toLowerCase().split(/\s+/).filter(Boolean), tests = words.map(test);
    let total = 0;
    for (const {el, rows} of works) {
      let shown = 0;
      for (const {row, text} of rows) {
        row.hidden = !tests.every(t => t(text));
        shown += !row.hidden;
      }
      el.hidden = shown === 0;
      total += shown;
      for (const d of el.querySelectorAll("details")) {
        const inner = d.classList.contains("formulas") ? d.querySelector("tbody > tr:not([hidden])")
          : words.some(w => d.textContent.toLowerCase().includes(w));
        d.open = words.length > 0 && Boolean(inner);
      }
    }
    count.textContent = words.length ? `${total} row${total === 1 ? "" : "s"}` : "";
  };
  const reveal = () => {
    const target = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (!target) return;
    if (target.closest("[hidden]")) { input.value = ""; filter(); }
    for (let d = target.closest("details"); d; d = d.parentElement.closest("details")) d.open = true;
    target.scrollIntoView();
  };
  input.closest("p").hidden = false;
  input.addEventListener("input", filter);
  window.addEventListener("hashchange", reveal);
  if (input.value) filter();
  reveal();
})();
</script>
"""

SHOWN = 6  # the names of a row beyond these are folded, if there are at least two
DEFINING = {"Definition", "Algorithm", "Procedure", "Framework", "Model", "Problem", "Assumption", "Condition",
            "Hypothesis", FORMULA}


def render_uses(kind: str, uses: list[Use]) -> str:
    """The declarations of one row: theorems without a tag first, for a definition or an algorithm the definitions."""
    def one(u: Use) -> str:
        short = u.name.removeprefix("ConvexAnalysis.")
        # line breaks at underscores and periods
        shown = re.sub(r"([_.])", r"\1<wbr>", html.escape(short))
        text = f'<a href="{html.escape(api_link(u.module, u.name))}"><code>{shown}</code></a>'
        if u.parts:
            text += " " + html.escape(" ".join(u.parts))
        if u.definition:
            text += " <i>def</i>"
        for t in u.tags:
            text += f' <i{" class=" + chr(34) + t + chr(34) if t == "counterexample" else ""}>{t}</i>'
        return text

    def fold(names: list[str], separator: str) -> str:
        if len(names) <= SHOWN + 1:
            return separator.join(names)
        return (separator.join(names[:SHOWN]) + f'<details class="fold"><summary>{len(names) - SHOWN} more</summary>'
                + separator.join(names[SHOWN:]) + "</details>")
    defining = kind in DEFINING
    uses = sorted(uses, key=lambda u: (u.definition != defining, bool(u.tags)))
    out = fold([one(u) for u in uses if u.first], "<br>")
    if later := [one(u) for u in uses if not u.first]:
        out += f'<div class="mentioned">mentioned by {fold(later, ", ")}</div>'
    return out


def row_anchor(key: str, kind: str, number: str, place: str) -> str:
    """The anchor of a row, for example `BC-theorem-16.3`, `NW-formula-3.6`, `HT-theorem-VII.3`."""
    parts = [kind.lower(), re.sub(r"[()]", "", number), re.sub(r"[()]", "", place)]
    return "-".join([key] + [re.sub(r"[^\w.]+", "-", p).strip("-") for p in parts if p])


def results_first(index: dict, bib: dict) -> list[str]:
    """The order of the works: Bauschke–Combettes, which the library follows, then books and papers by their results."""
    size = {key: sum(r[0] != FORMULA for r in rows) for key, rows in index.items()}
    return sorted(index, key=lambda k: (k != "BC", not bib[k]["book"], -size[k], k))


def render_page(index: dict, marks: dict, bib: dict) -> str:
    """The body of the page."""
    toc, body = [], []
    for key in results_first(index, bib):
        w, rows = bib[key], index[key]
        name = f'{w["authors"]}, <cite>{html.escape(w["title"])}</cite> ({w["year"]})'
        results = [r for r in rows if r[0] != FORMULA]
        formulas = [r for r in rows if r[0] == FORMULA]
        count = " and ".join(f"{len(r)} {n if len(r) > 1 else n[:-1]}"
                             for r, n in ((results, "results"), (formulas, "formulas")) if r)
        toc.append((w["book"], f'<li><a href="#{key}">{w["authors"]}</a> ({w["year"]}), {count}</li>'))
        body.append(f'<section class="work" data-work="{html.escape(key + " " + w["authors"])}">'
                    f'<h2 id="{key}">{name}</h2><p>Cited as <a href="docs/references.html#ref_{key}">[{key}]</a>.</p>')
        for group, head in ((results, "Result"), (formulas, "Formula")):
            if not group:
                continue
            lines = []
            for r in sorted(group, key=lambda r: (number_key(r[2]), number_key(r[1]), r[0])):
                kind, number, place = r
                label = f"{number} {place}".strip() if kind in (FORMULA, NUMBERED) else (
                    f"{RESULTS[kind] if '–' in number else kind} {number}")
                found = dict.fromkeys(mk for n in expand(number) for mk in marks.get((key, kind, n), []))
                links = "<br>".join(f'<a href="findings.html#{a}">{html.escape(t)}</a>' for t, a in found)
                anchor = html.escape(row_anchor(key, *r))
                lines.append(f'<tr id="{anchor}"><td>{html.escape(label)} <a class="row-link" href="#{anchor}" '
                             f'aria-label="Link to this row">#</a></td><td>{render_uses(kind, rows[r])}</td>'
                             f'<td>{links}</td></tr>')
            table = (f'<div class="table-wrap"><table class="index"><thead><tr><th>{head}</th><th>Lean declarations</th>'
                     f'<th>Findings</th></tr></thead><tbody>{"".join(lines)}</tbody></table></div>')
            summary = f"{len(group)} numbered formula{'s' if len(group) > 1 else ''}"
            body.append(f'<details class="fold formulas"><summary>{summary}</summary>{table}</details>'
                        if head == "Formula" and results else table)
        body.append("</section>")

    def listing(book: bool) -> str:
        return f'<ul>{"".join(t for b, t in toc if b == book)}</ul>'
    nav = f'<nav class="toc"><p>Books</p>{listing(True)}<p>Papers</p>{listing(False)}</nav>'
    return INTRO + nav + "\n".join(body) + SCRIPT


def load(path: Path) -> tuple[dict, dict, dict, list[str]]:
    """Index, marks from `FINDINGS.md`, works, and the citations not understood."""
    index, unread = build_index(json.loads(path.read_text(encoding="utf-8")))
    marks = findings((ROOT / "FINDINGS.md").read_text(encoding="utf-8"))
    bib = works((ROOT / "docs" / "references.bib").read_text(encoding="utf-8"))
    missing = [k for k in index if k not in bib]
    if missing:
        raise SystemExit(f"cited keys without an entry in docs/references.bib: {missing}")
    return index, marks, bib, unread


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    index, marks, bib, unread = load(Path(sys.argv[1]))
    for key in results_first(index, bib):
        rows = index[key]
        formulas = sum(r[0] == FORMULA for r in rows)
        pairs = sum(len(u) for u in rows.values())
        first = sum(u.first for us in rows.values() for u in us)
        print(f"{key}: {len(rows) - formulas} results, {formulas} formulas, {pairs} pairs "
              f"({first} from first sentences)")
    uses = [(u, (key, r)) for key, rows in index.items() for r, us in rows.items() for u in us]
    print(f"{len(index)} works, {sum(map(len, index.values()))} rows, {len(uses)} pairs, "
          f"{sum(u.first for u, _ in uses)} from first sentences, {sum(u.definition for u, _ in uses)} with a definition")
    for tag in dict.fromkeys([t for t, _ in TAGS]):
        tagged = [row for u, row in uses if tag in u.tags]
        print(f"  {tag}: {len(tagged)} pairs in {len(set(tagged))} rows")
    print(f"{len(unread)} citations not understood")
    for u in unread:
        print("  " + u)
    unplaced = unplaced_findings((ROOT / "FINDINGS.md").read_text(encoding="utf-8"), index)
    print(f"{len(unplaced)} entries or results of FINDINGS.md without a row")
    for u in unplaced:
        print("  " + u)


if __name__ == "__main__":
    main()
