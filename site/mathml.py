"""TeX to MathML at build time (`latex2mathml`); no script and no request to another server."""

import html
import re
from xml.etree import ElementTree

from latex2mathml.converter import convert

# `latex2mathml` writes a command it does not know as text, so a backslash that is left is an error
LEFTOVER = re.compile(r"\\(?:[A-Za-z]+|[{}])")


# what `latex2mathml` marks in a way that gets the spacing of another kind of symbol: infinity and the empty set
# are no operators (`-\infty` would be spaced as a difference), `\colon` is punctuation, the star of `f^*` takes
# no space; the bars of a norm have one height and no space, long arrows are relations
RESPACE = [("<mo>&#x0221E;</mo>", "<mi>&#x0221E;</mi>"), ("<mo>&#x02205;</mo>", "<mi>&#x02205;</mi>"),
           ("<mi>&#x0003A;</mi>", '<mo lspace="0" rspace="0.278em">&#x0003A;</mo>'),
           *((bar, '<mo stretchy="false" lspace="0" rspace="0">&#x02016;</mo>') for bar in (
               "<mi>&#x02016;</mi>", "<mo>&#x02016;</mo>", '<mo fence="false" stretchy="false">&#x02016;</mo>')),
           *((f"<mi>{arrow}</mi>", f'<mo lspace="0.278em" rspace="0.278em">{arrow}</mo>')
             for arrow in ("&#x027FA;", "&#x027F9;", "&#x027F8;")),
           ('<mo stretchy="false">&#x0007C;</mo>', '<mo stretchy="false" lspace="0" rspace="0">&#x0007C;</mo>'),
           ("<mo>&#x0002A;</mo>", '<mo lspace="0" rspace="0">&#x02217;</mo>')]


# a sign after an opening bracket, a relation or an operator takes no space; a bar may close, so it is left out
SIGN = re.compile(r"(<mo(?: [^>]*)?>(?!&#x02016;|&#x0007C;|&#x00029;|&#x0005D;|&#x0007D;|&#x027E9;)[^<]*</mo>)<mo>(&#x02212;|&#x0002B;)</mo>")


# operators that take their limits below in a displayed formula; `latex2mathml` sets them as subscripts
LIMITS = {"sup", "inf", "max", "min", "lim", "limsup", "liminf", "argmin", "argmax"}


def limits_below(mathml: str) -> str:
    """Put the subscripts of the operators in `LIMITS` below them."""
    root = ElementTree.fromstring(mathml)
    changed = False
    for node in root.iter():
        if node.tag.rpartition("}")[2] == "msub" and "".join(node[0].itertext()).strip() in LIMITS:
            node.tag = node.tag.replace("msub", "munder")
            changed = True
    if not changed:
        return mathml
    ElementTree.register_namespace("", "http://www.w3.org/1998/Math/MathML")
    return ElementTree.tostring(root, encoding="unicode")


# without braces `latex2mathml` drops the alphabet: `\\mathbb R` would come out as a plain R
ALPHABET = re.compile(r"(\\(?:mathbb|mathcal|mathbf|mathrm|mathit|mathfrak))\s+([A-Za-z0-9])")


class MathError(ValueError):
    pass


def to_mathml(tex: str, display: bool) -> str:
    """The MathML of a formula; a display formula is in a box of its own that scrolls if it is too wide."""
    bare = re.sub(r"\\[{}\\]", "", tex)
    depth = 0
    for c in bare:
        depth += {"{": 1, "}": -1}.get(c, 0)
        if depth < 0:
            break
    if depth:
        raise MathError(f"unbalanced braces in ${tex}$")
    try:
        out = convert(ALPHABET.sub(r"\1{\2}", tex.strip()), display="block" if display else "inline")
    except Exception as e:  # the converter has no common base class for its errors
        raise MathError(f"cannot convert ${tex}$: {type(e).__name__} {e}") from e
    if m := LEFTOVER.search(html.unescape(out)):
        raise MathError(f"unknown command {m.group()} in ${tex}$ (use \\operatorname{{...}} for an operator name)")
    for old, new in RESPACE:
        out = out.replace(old, new)
    out = SIGN.sub(r'\1<mo lspace="0" rspace="0">\2</mo>', out)
    if display:
        out = limits_below(out)
    return f'<span class="math-display">{out}</span>' if display else out
