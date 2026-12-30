#!/usr/bin/env python3
"""Compute the edges of the dependency diagrams, `deps.json`, from the declaration map of the website.

    python3 site/figures/refresh_deps.py CACHE_DIR [--data URL_OR_DIR]

Run it after a change to the nodes in `depgraph.py`, and when a proof of one of them changes its route. It
reads the bundle that LeanViz (https://github.com/keithadler/leanviz) builds of the library and that the
website publishes: `names.txt` (one name per id) and `graph.bin` (for each id the ids that its type and value
refer to). `CACHE_DIR` holds the downloads (about 25 MB) and is best outside the repository; delete it to
fetch the newest. `--data` may name a local bundle instead.

An edge A -> B between two nodes means that A is reachable from B along these references, hence that B uses A
directly or through other declarations; edges that follow from two others are dropped.
"""

import argparse
import array
import gzip
import json
import struct
import sys
import urllib.request
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from figures.depgraph import DEPS, TOPICS  # noqa: E402

LIVE = "https://formalconvexity.dev/leanviz/data/convex-analysis"


def fetch(cache: Path, data: str, name: str) -> bytes:
    if not data.startswith("http"):
        return (Path(data) / name).read_bytes()
    file = cache / name
    if not file.exists():
        cache.mkdir(parents=True, exist_ok=True)
        with urllib.request.urlopen(f"{data}/{name}") as response:
            file.write_bytes(response.read())
    return file.read_bytes()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("cache", type=Path)
    parser.add_argument("--data", default=LIVE)
    args = parser.parse_args()
    manifest = json.loads(fetch(args.cache, args.data, "manifest.json"))
    names = gzip.decompress(fetch(args.cache, args.data, "names.txt.gz")).decode().split("\n")
    graph = gzip.decompress(fetch(args.cache, args.data, "graph.bin.gz"))
    if graph[:4] != b"LVG1":
        raise SystemExit("graph.bin is not in the format this script knows")
    count, references, _ = struct.unpack_from("<3I", graph, 4)
    offsets = array.array("I", graph[16:16 + 4 * (count + 1)])
    start = 16 + 4 * (count + 1)
    targets = array.array("I", graph[start:start + 4 * references])
    ids: dict[str, int] = {}
    for i, name in enumerate(names):
        ids.setdefault(name, i)

    def reach(root: int) -> set[int]:
        seen, todo = {root}, [root]
        for v in todo:
            for t in targets[offsets[v]:offsets[v + 1]]:
                if t not in seen:
                    seen.add(t)
                    todo.append(t)
        return seen

    reached: dict[str, set[int]] = {}
    topics = {}
    for topic, (_, nodes) in TOPICS.items():
        for _, name, _, _ in nodes:
            full = f"ConvexAnalysis.{name}"
            if full not in ids:
                raise SystemExit(f"no declaration {full} in the bundle")
            if name not in reached:
                reached[name] = reach(ids[full])
        uses = {(a, b) for a, x, _, _ in nodes for b, y, _, _ in nodes
                if a != b and ids[f"ConvexAnalysis.{x}"] in reached[y]}
        topics[topic] = sorted([a, b] for a, b in uses
                               if not any((a, c) in uses and (c, b) in uses for c, _, _, _ in nodes))
    lines = ",\n".join(f'    "{t}": {json.dumps(e)}' for t, e in topics.items())
    DEPS.write_text(f'{{\n  "generated": "{manifest["generated"]}",\n  "topics": {{\n{lines}\n  }}\n}}\n',
                    encoding="utf-8")
    for topic, found in topics.items():
        print(f"{topic}: {len(found)} edges")


if __name__ == "__main__":
    main()
