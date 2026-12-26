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
* a tag, where the words next to the citation say how the two are related (`TAGS`), or where the sentence says that
  something is false or fails (`CAVEAT`). No tag means only that none of these phrases was found.

The marks on results come from the entries of `FINDINGS.md`, whose titles name the results they are about.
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
           "Assumption": "Assumptions", "Condition": "Conditions", "Problem": "Problems", "Model": "Models"}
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


# Tags read off the words directly before a citation, the first match wins.
_OF = r"(?:(?:the|its|a|an|this|part|parts|half|step|steps) )*"
TAGS = [
    ("the remark next to it", r"remarks? (?:after|before|following)"),
    ("corrected", r"\bcorrected (?:form|version|statement)s? of"),
    ("proof", r"\b(?:proofs?|argument) (?:of|in|after|behind)|\b(?:step|bound|display|identity) in the proof of"),
    ("special case", r"\b(?:special|particular|the|a|interior|polyhedral|smooth) cases? of"),
    ("more general", r"\b(?:more general than|generali[sz](?:es|ation of|ing)|extends)"),
    ("sharper", r"\b(?:sharper (?:form|version) of|(?:sharper|stronger) than(?: the (?:statement|bound) of)?|sharpens|strengthens)"),
    ("variant", r"\b(?:variants?|analogues?|(?<!precise )versions?) of"),
    ("compare", r"\b(?:compare(?: with)?|cf\.?|unlike|see(?: also)?|not follow from|differs from)"),
    ("setting", r"\b(?:hypothes[ie]s|settings?|sense|notation|assumptions?|language) of"),
    ("part", r"\b(?:part|half|core|direction|implication|assertion|sentence) of"),
]
TAGS = [(tag, re.compile(rf"(?:{rx}) {_OF}$", re.I)) for tag, rx in TAGS]
MENTION = {"compare"}  # these are listed under "mentioned by" also from the first sentence
CAVEAT = re.compile(r"\b(?:false|fails?|failure|counterexamples?|cannot hold|misprint|do(?:es)? not satisfy|contrary to)\b", re.I)
# `in the sense of [NW, Definition 15.1][NW]` is about the notion, whatever the sentence says is false
NOTION = re.compile(r"\b(?:sense|notation|language|hypotheses|setting) of $", re.I)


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


def citations(entry: dict) -> tuple[list[tuple[str, Locator, bool, list[str]]], list[str]]:
    """The results cited in one docstring, as `(key, locator, first, tags)`, and the citations not understood."""
    out, unread = [], []
    for i, sentence in enumerate(sentences(entry["doc"])):
        caveat = CAVEAT.search(re.sub(r"`[^`]*`", "", CITATION.sub("", sentence)))
        chain = []  # the tags of the previous citation: `special case of [A][A] and [B][B]`
        end = None
        for m in CITATION.finditer(sentence):
            label, key = m.groups()
            before = sentence[:m.start()].replace("*", "").replace("(", " ").rstrip() + " "
            before = re.sub(r"\s+", " ", before)
            if end is None or not re.fullmatch(r"[\s,]*(?:and|or)?\s*", sentence[end:m.start()]):
                chain = next(([tag] for tag, rx in TAGS if rx.search(before)), [])
            end = m.end()
            if "," not in label:
                continue
            found, bad = parse_locator(label.split(",", 1)[1])
            if bad:
                unread.append(f"{entry['name']}: [{label}][{key}]")
            for loc in found:
                tags = chain + (["proof"] if loc.proof and "proof" not in chain else [])
                first = i == 0 and not MENTION & set(tags)
                out.append((key, loc, first, tags + (["caveat"] if caveat and not NOTION.search(before) else [])))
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
            use = uses.setdefault(entry["name"], Use(entry["name"], entry["module"], [], first, []))
            if first and not use.first:  # what the first sentence says counts
                use.first, use.tags = True, []
            if first == use.first:
                use.tags += [t for t in tags if t not in use.tags]
            use.parts += [p for p in loc.parts if p not in use.parts and not place]
    return {key: {r: list(uses.values()) for r, uses in rows.items()} for key, rows in index.items()}, unread


# ---- FINDINGS.md

AUTHORS = {"Bolte–Pauwels 2021": "BoltePauwels2021", "Bolte–Pauwels": "BoltePauwels2021",
           "Bauschke–Combettes": "BC", "Nocedal–Wright": "NW", "Horst–Tuy": "HT", "Nesterov": "Nesterov",
           "Neumaier": "Neumaier1990", "Beck": "Beck", "Gonzaga–Karas–Vanti": "GonzagaKarasVanti2004",
           "Granas–Dugundji": "GranasDugundji2003"}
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


def findings(text: str) -> dict:
    """`{(key, kind, number): [(label, anchor)]}` from the titles of the entries.

    An entry names its results in the title (`**Nesterov, Theorem 4.2.4**`) or in the parenthesis after it
    (`**Mirror descent** (Beck, Lemmas 9.14 and 9.25, ...)`). Only what can be read as results is used.
    """
    out: dict = defaultdict(list)
    for section, title, after in finding_titles(text):
        source = title if any(title.startswith(a + ",") for a in AUTHORS) else after.partition("(")[2]
        author = next((a for a in AUTHORS if source.startswith(a + ",")), None)
        if author is None:
            continue
        source = source[len(author) + 1:]
        about = re.match(r"\s*(the remark (?:after|before)|proof of) ", source)
        words = source[about.end():] if about else source
        # read up to the first word that does not belong to a list of results
        words = re.match(rf"(?:\s*(?:{'|'.join(SINGULAR)}|{_NUM}(?:–{_NUM})?|\([^)]*\)|,|and)(?=[\s,)(]|$))*",
                         words).group()
        for loc in parse_locator(words)[0]:
            parts = f"{' '.join(loc.parts)}: " if loc.parts and loc.kind != FORMULA else ""
            label = (f"{about.group(1)} it: " if about and "remark" in about.group(1) else parts) + SECTIONS[section]
            for number in expand(loc.number):
                mark = (label, slug(title))
                if mark not in out[(AUTHORS[author], loc.kind, number)]:
                    out[(AUTHORS[author], loc.kind, number)].append(mark)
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
<p>From results in books and papers to the Lean declarations of this library whose docstrings cite them. It is an index of
<em>our formalization</em>, made by a script from the citations in the docstrings, and no table of contents of the works: a result that no
docstring cites is missing here, and a result that is listed is not always proved in full.</p>
<p><strong>How to read a row.</strong> The names in the second column cite the result in the first sentence of the docstring, which
says what the declaration states. After "mentioned by" are the names whose docstring cites it later, or only to compare. Parts such as (ii) follow the name that cites them.</p>
<p><strong>How reliable the tags are.</strong> A tag in italics repeats the words next to the citation: <i>part</i>, <i>proof</i> (cited for its proof
or a step of it), <i>special case</i>, <i>more general</i>, <i>sharper</i>, <i>variant</i>, <i>corrected</i>, <i>compare</i>, <i>setting</i> (cited for hypotheses or
notation), <i>the remark next to it</i>. <i class="caveat">caveat</i> means that the sentence with the citation says that something is false or
fails; the declaration may be a counterexample to the printed statement. The script cannot tell more than that. A name
<strong>without a tag need not state the result as printed</strong>: hypotheses, generality or constants can differ, and the docstring says how.
Read the docstring and the Lean statement before you rely on an entry.</p>
<p>The last column links the entries of <a href="findings.html">Findings</a> about the result: statements that are false as
stated, gaps in proofs, and weaker hypotheses here. Formulas are listed after the results of each work; sections and chapters are not listed.</p>
"""


def render_uses(uses: list[Use]) -> str:
    """The declarations of one row."""
    def one(u: Use) -> str:
        short = u.name.removeprefix("ConvexAnalysis.")
        # line breaks at underscores and periods
        shown = re.sub(r"([_.])", r"\1<wbr>", html.escape(short))
        text = f'<a href="{html.escape(api_link(u.module, u.name))}"><code>{shown}</code></a>'
        if u.parts:
            text += " " + html.escape(" ".join(u.parts))
        for t in u.tags:
            text += f' <i{" class=" + chr(34) + "caveat" + chr(34) if t == "caveat" else ""}>{t}</i>'
        return text
    first = [one(u) for u in uses if u.first]
    later = [one(u) for u in uses if not u.first]
    out = "<br>".join(first)
    if later:
        out += f'<div class="mentioned">mentioned by {", ".join(later)}</div>'
    return out


def render_page(index: dict, marks: dict, bib: dict) -> str:
    """The body of the page."""
    size = {key: len(rows) for key, rows in index.items()}
    order = sorted(index, key=lambda k: (not bib[k]["book"], -size[k], k))
    toc, body = [], []
    for key in order:
        w, rows = bib[key], index[key]
        name = f'{w["authors"]}, <cite>{html.escape(w["title"])}</cite> ({w["year"]})'
        results = [r for r in rows if r[0] != FORMULA]
        formulas = [r for r in rows if r[0] == FORMULA]
        count = " and ".join(f"{len(r)} {n if len(r) > 1 else n[:-1]}"
                             for r, n in ((results, "results"), (formulas, "formulas")) if r)
        toc.append((w["book"], f'<li><a href="#{key}">{w["authors"]}</a> ({w["year"]}), {count}</li>'))
        body.append(f'<h2 id="{key}">{name}</h2><p>Cited as <a href="docs/references.html#ref_{key}">[{key}]</a>.</p>')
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
                lines.append(f"<tr><td>{html.escape(label)}</td><td>{render_uses(rows[r])}</td><td>{links}</td></tr>")
            table = (f'<table class="index"><thead><tr><th>{head}</th><th>Lean declarations</th><th>Findings</th></tr>'
                     f'</thead><tbody>{"".join(lines)}</tbody></table>')
            body.append(f"<details><summary>{len(group)} numbered formulas</summary>{table}</details>"
                        if head == "Formula" and results else table)
    def listing(book):
        return f'<ul>{"".join(t for b, t in toc if b == book)}</ul>'
    nav = f'<nav class="toc"><p>Books</p>{listing(True)}<p>Papers</p>{listing(False)}</nav>'
    return INTRO + nav + "\n".join(body)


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
    for key in sorted(index, key=lambda k: (not bib[k]["book"], -len(index[k]))):
        rows = index[key]
        formulas = sum(r[0] == FORMULA for r in rows)
        pairs = sum(len(u) for u in rows.values())
        first = sum(u.first for us in rows.values() for u in us)
        print(f"{key}: {len(rows) - formulas} results, {formulas} formulas, {pairs} pairs "
              f"({first} from first sentences)")
    print(f"{len(unread)} citations not understood")
    for u in unread:
        print("  " + u)


if __name__ == "__main__":
    main()
