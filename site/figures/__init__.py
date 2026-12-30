"""The figures of the website: SVG made at build time from the functions they show.

`html(name)` is the `<figure>` that the directive `{{figure: NAME}}` of a page stands for. The pictures of
functions are in `plots.py`, the dependency diagrams of the topic pages in `depgraph.py`.
`test_figures.py` checks the facts that the pictures show.
"""

from figures import depgraph, plots


def names() -> list[str]:
    return [*plots.FIGURES, *(f"deps-{topic}" for topic in depgraph.TOPICS)]


def html(name: str) -> str:
    if name.startswith("deps-") and name.removeprefix("deps-") in depgraph.TOPICS:
        return depgraph.figure(name.removeprefix("deps-"))
    if name in plots.FIGURES:
        return plots.FIGURES[name]()
    raise ValueError(f"no figure {name}; there are {', '.join(names())}")
