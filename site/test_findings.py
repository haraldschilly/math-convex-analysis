#!/usr/bin/env python3
"""Tests of `site/findings.py`: every entry of `FINDINGS.md` is on the pages, with a source and a kind.

    python3 site/test_findings.py
"""

import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import book_index  # noqa: E402
import findings  # noqa: E402


def main() -> None:
    text = (findings.ROOT / "FINDINGS.md").read_text(encoding="utf-8")
    found = findings.entries(text)
    bad = []
    items = len(re.findall(r"(?m)^- \*\*", text))
    if len(found) != items or len(book_index.finding_titles(text)) != items:
        bad.append(f"FINDINGS.md has {items} entries, the page {len(found)}, "
                   f"the index of cited results {len(book_index.finding_titles(text))}")
    names = findings.source_names()
    kinds = [kind for kind, _ in findings.KINDS.values()]
    anchors = [e.anchor for e in found]
    for e in found:
        if e.kind not in kinds:
            bad.append(f"{e.title}: no kind")
        if not e.sources or any(s not in names for s in e.sources):
            bad.append(f"{e.title}: sources {e.sources}")
        if not findings.summary(e):
            bad.append(f"{e.title}: no summary")
        if e.kind == findings.OWN_PAGES:
            parts = e.parts
            missing = [label for label in ("Problem", "Lean") if label not in parts]
            order = [label for label in parts if label]
            if missing or order != [label for label in findings.HEADINGS if label in order]:
                bad.append(f"{e.title}: parts {order}, missing {missing}")
    bad += [f"two entries with the anchor {a}" for a in sorted(set(anchors)) if anchors.count(a) > 1]
    if bad:
        sys.exit("\n".join(bad))
    own = sum(e.kind == findings.OWN_PAGES for e in found)
    print(f"OK: page of findings ({len(found)} entries, {own} with a page of their own)")


if __name__ == "__main__":
    main()
