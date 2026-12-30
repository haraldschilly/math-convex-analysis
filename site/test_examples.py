#!/usr/bin/env python3
"""Tests of the pages of the worked examples (`site/examples.py`), on a built site.

    python3 site/test_examples.py SITE_DIR

Every line of code of every file in `Examples/` must be on its page, in the order of the file, and the index
must link every page. With the `.ilean` files of `lake build Examples`, the code must link the library as Lean
resolves its names.
"""

import html
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import examples  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def code_lines(source: str) -> list[str]:
    """The non-blank lines outside the block comments that start in the first column. Written apart from
    `examples.segments`, on purpose."""
    out, depth = [], 0
    for line in source.split("\n"):
        if depth or line.startswith("/-"):
            depth += line.count("/-") - line.count("-/")
        elif line.strip():
            out.append(line)
    return out


def text_of(pre: str) -> str:
    return html.unescape(re.sub(r"<[^>]+>", "", pre))


def main() -> None:
    site = Path(sys.argv[1])
    files = sorted((ROOT / "Examples").glob("*.lean"))
    assert files, "no examples"
    index = (site / "examples" / "index.html").read_text(encoding="utf-8")
    bad, lines = [], 0
    linked: dict[str, str] = {}
    for file in files:
        name = f"{examples.slug(file.stem)}.html"
        page = (site / "examples" / name).read_text(encoding="utf-8")
        blocks = re.findall(r'<pre class="highlight"><code>(.*?)</code></pre>', page, re.S)
        shown = [line for block in blocks for line in text_of(block).split("\n")]
        at = 0
        for line in code_lines(file.read_text(encoding="utf-8")):
            lines += 1
            try:
                at = shown.index(line, at) + 1
            except ValueError:
                bad.append(f"{file.name}: not on the page, or out of order: {line}")
        if f'href="{name}"' not in index:
            bad.append(f"examples/index.html does not link {name}")
        linked[file.stem] = " ".join(blocks)
    if (examples.ILEAN / "Lasso.ilean").exists():
        for stem, code in linked.items():
            if not re.search(r'href="(?:\.\./|https://formalconvexity\.dev/)docs/ConvexAnalysis/[\w/]+\.html#', code):
                bad.append(f"{stem}.lean: no link into the library")
        # an opened namespace, and `h.foo`, which needs the type of `h`
        for stem, anchor in (("Lasso", "ConvexAnalysis.isMinOn_lasso_iff"),
                             ("ConvexFunctions", "ConvexAnalysis.ConvexFun.lipschitzWith_prox")):
            if f'#{anchor}"' not in linked[stem]:
                bad.append(f"{stem}.lean: no link to {anchor}")
    else:
        print("test_examples.py: the examples are not built, links in the code are not tested")
    print("\n".join(bad) or f"Checked {lines} lines of code on {len(files)} pages.")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
