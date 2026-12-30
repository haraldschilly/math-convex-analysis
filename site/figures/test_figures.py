#!/usr/bin/env python3
"""Check what the figures show, and that the dependency diagrams name declarations that exist.

    python3 site/figures/test_figures.py DOCSTRINGS_JSON
"""

import json
import math
import re
import sys
import xml.dom.minidom
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import figures  # noqa: E402
import findings  # noqa: E402
from figures import depgraph as d  # noqa: E402
from figures import plots as p  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]


def grid(a: float, b: float, n: int = 600):
    return [a + (b - a) * i / n for i in range(n + 1)]


def check(value: bool, what: str) -> None:
    if not value:
        raise SystemExit(f"test_figures: {what}")


def pictures() -> None:
    ys = grid(-8, 8)
    for u in (*p.SLOPES, -1, 1):
        check(all(u * y <= p.kinked(y) + 1e-12 for y in ys), f"slope {u} is no subgradient")
    check(any(1.01 * y > p.kinked(y) for y in grid(0, 0.1)), "the subdifferential is larger than [-1, 1]")

    gaps = [(p.SLOPE * x - p.smooth(x), x) for x in ys]
    check(abs(max(gaps)[0] - p.conjugate_of_smooth(p.SLOPE)) < 1e-4 and abs(max(gaps)[1] - p.SLOPE) < 0.02,
          "the largest gap is not the conjugate")

    ss = grid(0, 60)
    values = [p.lp_value(s) for s in ss]
    check(p.lp_value(36) == -600 == p.lp_dual_bound(36), "the value of the linear program at 36")
    check(all(p.lp_dual_bound(s) <= v + 1e-9 for s, v in zip(ss, values)), "weak duality fails")
    check(all(values[i] <= (values[i - 1] + values[i + 1]) / 2 + 1e-9 for i in range(1, len(ss) - 1)),
          "the value function is not convex")

    for x in grid(-3, 4, 40):
        inner = min((p.wedge(y) + (y - x) ** 2 / (2 * p.GAMMA), y) for y in grid(-12, 12, 24000))
        check(abs(inner[0] - p.wedge_envelope(x)) < 1e-5, f"the envelope at {x}")
        check(abs(inner[1] - p.wedge_prox(x, p.GAMMA)) < 2e-3, f"the proximal point at {x}")
        check(p.wedge_envelope(x) <= p.wedge(x) + 1e-12, "the envelope is above the function")
    check(min(grid(-4, 4, 800), key=p.wedge_envelope) == 0 == min(grid(-4, 4, 800), key=p.wedge),
          "the envelope has other minimizers")

    for x in grid(-3, 3, 30):
        best = min(grid(-4, 4, 8000), key=lambda y: p.THRESHOLD * abs(y) + (y - x) ** 2 / 2)
        check(abs(best - p.soft(x)) < 2e-3, f"soft thresholding at {x}")

    runs = p.runs()
    check(p.objective(p.MINIMIZER) <= min(p.objective([v + e * (i == j) for j, v in enumerate(p.MINIMIZER)])
                                          for i in range(p.DIM) for e in (-1e-4, 1e-4)), "not the minimizer")
    for name, (errors, bounds) in runs.items():
        check(all(-1e-12 <= e <= b * (1 + 1e-12) for e, b in zip(errors[1:], bounds[1:])), f"{name} above its bound")
    last = {name: errors[-1] for name, (errors, _) in runs.items()}
    check(last["vfista"] < last["fista"] < last["ista"], "the order of the methods in the picture")

    lo, hi = p.newton_set()
    check((lo, hi) == (1.375, 1.4375) and p.BOX[0] < lo <= math.sqrt(2) <= hi < p.BOX[1], "the Newton set")
    xs = grid(*p.BOX, 60)
    check(all(p.SLOPE_SET[0] - 1e-9 <= (p.root_function(a) - p.root_function(b)) / (a - b)
              <= p.SLOPE_SET[1] + 1e-9 for a in xs for b in xs if a != b), "slopes outside the enclosure")

    for u in grid(-3, 3, 60):  # no Fréchet subgradient: some nearby y violates the inequality to first order
        check(any(p.vee(t) - u * t < -0.5 * abs(t) for t in (1e-6, -1e-6)), f"{u} is a Fréchet subgradient")
    slopes = {round((p.vee(x + 1e-7) - p.vee(x)) / 1e-7) for x in grid(-0.1, 0.1, 41) if x}
    check(slopes == set(p.LIMITING) and p.CLARKE == (min(slopes), max(slopes)), "the slopes near 0")

    points = [(r * math.cos(a), r * math.sin(a)) for r in (0, 0.5, 0.9, 1) for a in grid(0, 2 * math.pi, 36)[1:-1]]
    points = [(1.0, 0.0), *points]
    for a in points:
        for b in points:
            mid = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
            check(p.disk_value(*mid) >= (p.disk_value(*a) + p.disk_value(*b)) / 2 - 1e-9, "not concave")
    check(p.disk_value(math.cos(1e-4), math.sin(1e-4)) < -1.999, "the infimum is not near -2")
    check(min(p.disk_value(*a) for a in points) > -2, "-2 is attained")

    for x in grid(1e-2, 0.5, 100):
        check(p.excess(x) > 0, f"the unit step is accepted at {x}")
    check(abs(p.excess(1e-2) / 1e-8 - 0.75) < 0.01, "the excess is not about 3 x^4 / 4")
    q = p.START + p.newton_direction(p.START)
    check(p.quartic(q) > p.armijo_line(p.START, 1), "the picture of the unit step")

    check(all(p.constraint(x) <= 0 for x in [*grid(-1, 0), 1.0]), "not feasible")
    check(all(p.constraint(x) > 0 for x in grid(-3, 3) if (x < -1 or x > 0) and abs(x - 1) > 1e-9),
          "more feasible points")
    minima = [p.auxiliary_minimum(t)[1] for t in (*p.TIMES, 1e4)]
    check(all(m > -1 + 0.5 for m in minima) and abs(minima[-1]) < 0.01, "the auxiliary minima do not tend to 0")


def drawings(known: set[str]) -> None:
    for name in figures.names():
        out = figures.html(name)
        for svg in re.findall(r"<svg\b.*?</svg>", out, re.S):
            xml.dom.minidom.parseString(svg.replace("<svg ", '<svg xmlns="http://www.w3.org/2000/svg" ', 1))
        check("nan" not in re.findall(r'[\s,ML](nan)', out) and "role=" in out and "<desc" in out,
              f"{name}: no description, or a number is missing")
    for topic, (page, nodes) in d.TOPICS.items():
        keys = [n[0] for n in nodes]
        check(len(set(keys)) == len(keys) <= 12, f"{topic}: at most 12 different nodes")
        for _, declaration, _, _ in nodes:
            check(f"ConvexAnalysis.{declaration}" in known, f"no declaration {declaration}")
        check(all(a in keys and b in keys for a, b in d.edges(topic)),
              f"{topic}: deps.json does not match the nodes; run refresh_deps.py")
    text = (ROOT / "FINDINGS.md").read_text(encoding="utf-8")
    slugs = {e.path.removeprefix("findings/").removesuffix(".html")
             for e in findings.entries(text) if e.kind == findings.OWN_PAGES}
    check(set(findings.FIGURES) <= slugs, "a figure for a finding that has no page")
    used = [n for f in (ROOT / "site" / "pages").rglob("*.md")
            for n in re.findall(r"^\{\{figure: (\S+)\}\}$", f.read_text(encoding="utf-8"), re.M)]
    unused = set(figures.names()) - set(used) - set(findings.FIGURES.values())
    check(not unused, f"figures on no page: {', '.join(sorted(unused))}")


def main() -> None:
    entries = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
    pictures()
    drawings({e["name"] for e in entries})
    print(f"Checked {len(figures.names())} figures.")


if __name__ == "__main__":
    main()
