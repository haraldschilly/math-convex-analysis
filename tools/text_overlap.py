#!/usr/bin/env python3
"""List passages of the repository that share a run of words with a reference text.

    tools/text_overlap.py TEXT_DIR [MIN_WORDS]

TEXT_DIR holds plain-text extractions (`pdftotext`) of the books and papers the library cites; it stays outside the
repository. Every run of at least MIN_WORDS (default 9) equal words, ignoring case, formulas and punctuation, is
printed as `words | file:line | source | passage`, the longest first. Titles in the references and short technical
phrases are expected hits. See "Copyright" in AGENTS.md for what to do with the others. The script does not find
paraphrases, and it knows only the texts in TEXT_DIR.
"""
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path


def words(text):
    text = re.sub(r"-[ \t]*\n[ \t]*(?=[a-z])", lambda m: " " * len(m.group()), text)
    return [(m.group().lower(), m.start(), m.end()) for m in re.finditer(r"[^\W\d_]{2,}", text)]


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    sources = sorted(Path(sys.argv[1]).glob("*.txt"))
    if not sources:
        sys.exit(f"no .txt files in {sys.argv[1]}")
    runs = defaultdict(set)
    for k, path in enumerate(sources):
        ws = [w[0] for w in words(path.read_text(errors="replace"))]
        if len(ws) < 1000:
            print(f"warning: {path.name} has only {len(ws)} words (a scan without text?)", file=sys.stderr)
        for i in range(len(ws) - n + 1):
            runs[tuple(ws[i:i + n])].add(k)
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip())
    files = subprocess.check_output(["git", "ls-files", "-z"], text=True, cwd=root).split("\0")
    hits = []
    for name in files:
        if not name.endswith((".lean", ".md", ".tex", ".txt", ".html")):
            continue
        text = (root / name).read_text(errors="replace")
        ws = words(text)
        keys = [w[0] for w in ws]
        i = 0
        while i <= len(ws) - n:
            common = set(runs.get(tuple(keys[i:i + n]), ()))
            if not common:
                i += 1
                continue
            j = i + 1
            while j <= len(ws) - n and common & runs.get(tuple(keys[j:j + n]), set()):
                common &= runs[tuple(keys[j:j + n])]
                j += 1
            end = j + n - 1
            passage = " ".join(text[max(0, ws[i][1] - 2):ws[end - 1][2] + 2].split())
            line = text.count("\n", 0, ws[i][1]) + 1
            hits.append((end - i, f"{name}:{line}", sources[min(common)].stem[:40], passage))
            i = end
    for hit in sorted(hits, key=lambda h: (-h[0], h[1])):
        print(*hit, sep=" | ")


if __name__ == "__main__":
    main()
