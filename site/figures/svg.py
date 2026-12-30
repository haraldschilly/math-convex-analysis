"""What the figures share: a coordinate system, a few shapes, and the `<figure>` around them.

Colours, line widths and dashes are classes of `site/style.css`, so that the figures follow light and dark
mode. A plot is `WIDTH` units wide and at most as wide as its column: on a phone 360 px wide, one unit is
about 0.96 px, so text of 12.5 units stays legible.
"""

import html
import math
import re

import mathml

WIDTH = 340


def number(v: float) -> str:
    return f"{v:.2f}".rstrip("0").rstrip(".").replace("-0", "-0") or "0"


class Plot:
    """A part of an SVG with coordinates: `xlim`, `ylim` of the data in the box `(left, top, width, height)`."""

    def __init__(self, xlim, ylim, height: float, top: float = 0, left: float = 6, width: float = WIDTH - 12):
        self.xlim, self.ylim = xlim, ylim
        self.left, self.top, self.width, self.height = left, top, width, height
        self.items: list[str] = []

    def x(self, v: float) -> float:
        return self.left + (v - self.xlim[0]) / (self.xlim[1] - self.xlim[0]) * self.width

    def y(self, v: float) -> float:
        return self.top + (self.ylim[1] - v) / (self.ylim[1] - self.ylim[0]) * self.height

    def point(self, p) -> str:
        return f"{number(self.x(p[0]))},{number(self.y(p[1]))}"

    def path(self, points, cls: str) -> None:
        """A polyline, cut where it leaves the box vertically."""
        pieces, piece = [], []
        low, high = self.ylim
        for a, b in zip(points, points[1:]):
            dy = b[1] - a[1]
            t0, t1 = 0.0, 1.0
            if dy:
                s, t = sorted(((low - a[1]) / dy, (high - a[1]) / dy))
                t0, t1 = max(t0, s), min(t1, t)
            elif not low <= a[1] <= high:
                t0, t1 = 1.0, 0.0
            if t0 > t1:
                pieces.append(piece)
                piece = []
                continue
            p, q = ((a[0] + t * (b[0] - a[0]), a[1] + t * dy) for t in (t0, t1))
            if not piece or t0 > 0:
                pieces.append(piece)
                piece = [p]
            piece.append(q)
            if t1 < 1:
                pieces.append(piece)
                piece = []
        pieces.append(piece)
        d = "".join("M" + " L".join(self.point(p) for p in piece) for piece in pieces if len(piece) > 1)
        self.items.append(f'<path class="{cls}" d="{d}"/>')

    def curve(self, f, cls: str, a: float | None = None, b: float | None = None, n: int = 240) -> None:
        a, b = self.xlim[0] if a is None else a, self.xlim[1] if b is None else b
        self.path([(x, f(x)) for x in (a + (b - a) * i / n for i in range(n + 1))], cls)

    def segment(self, p, q, cls: str) -> None:
        self.path([p, q], cls)

    def dot(self, p, cls: str = "dot", r: float = 4) -> None:
        self.items.append(f'<circle class="{cls}" cx="{number(self.x(p[0]))}" cy="{number(self.y(p[1]))}" r="{r}"/>')

    def text(self, p, content: str, anchor: str = "middle", dx: float = 0, dy: float = 0, cls: str = "") -> None:
        self.items.append(text(self.x(p[0]) + dx, self.y(p[1]) + dy, content, anchor, cls))

    def rect(self, a, b, cls: str) -> None:
        x0, x1 = sorted((self.x(a[0]), self.x(b[0])))
        y0, y1 = sorted((self.y(a[1]), self.y(b[1])))
        self.items.append(f'<rect class="{cls}" x="{number(x0)}" y="{number(y0)}" width="{number(x1 - x0)}" '
                          f'height="{number(y1 - y0)}"/>')

    def xaxis(self, ticks=(), labels=None, at: float = 0, name: str = "") -> None:
        self.segment((self.xlim[0], at), (self.xlim[1], at), "axis")
        for i, t in enumerate(ticks):
            y = self.y(at)
            self.items.append(f'<path class="axis" d="M{number(self.x(t))},{number(y - 3)}v6"/>')
            self.text((t, at), labels[i] if labels else number(t), dy=17, cls="tick")
        if name:
            self.text((self.xlim[1], at), name, "end", dy=-7, cls="tick")

    def yaxis(self, ticks=(), labels=None, at: float = 0, name: str = "") -> None:
        self.segment((at, self.ylim[0]), (at, self.ylim[1]), "axis")
        for i, t in enumerate(ticks):
            x = self.x(at)
            self.items.append(f'<path class="axis" d="M{number(x - 3)},{number(self.y(t))}h6"/>')
            self.text((at, t), labels[i] if labels else number(t), "end", dx=-6, dy=4, cls="tick")
        if name:
            self.text((at, self.ylim[1]), name, "start", dx=6, dy=11, cls="tick")

    def __str__(self) -> str:
        return "".join(self.items)


def text(x: float, y: float, content: str, anchor: str = "middle", cls: str = "") -> str:
    """Text at pixel coordinates; `_{...}` is a subscript and `^{...}` a superscript."""
    parts = re.split(r"([_^])\{([^}]*)\}", content)
    out = html.escape(parts[0])
    for mark, inner, rest in zip(parts[1::3], parts[2::3], parts[3::3]):
        down = 3 if mark == "_" else -5
        out += f'<tspan class="sub" dy="{down}">{html.escape(inner)}</tspan>'
        out += f'<tspan dy="{-down}">{html.escape(rest) or "&#8203;"}</tspan>'
    cls = f' class="{cls}"' if cls else ""
    return f'<text x="{number(x)}" y="{number(y)}" text-anchor="{anchor}"{cls}>{out}</text>'


def math_text(source: str) -> str:
    """A caption: `$...$` is maths."""
    parts = re.split(r"\$([^$]+)\$", source)
    return "".join(mathml.to_mathml(p, False) if i % 2 else p for i, p in enumerate(parts))


def swatch(cls: str) -> str:
    """The sample of a line or a mark in a legend."""
    if cls in ("dot", "dot2", "dot3", "hole") or cls.startswith("area"):
        shape = (f'<circle class="{cls}" cx="14" cy="6" r="4"/>' if not cls.startswith("area")
                 else f'<rect class="{cls}" x="2" y="1" width="24" height="10"/>')
    else:
        shape = f'<path class="{cls}" d="M1,6H27"/>'
    return f'<svg class="swatch" viewBox="0 0 28 12" width="28" height="12" aria-hidden="true">{shape}</svg>'


def figure(name: str, title: str, desc: str, body: str, height: float, caption: str, legend=()) -> str:
    """A plot with its caption; `legend` lists `(class, text)`, where `$...$` in the text is maths."""
    items = "".join(f"<li>{swatch(cls)}<span>{math_text(label)}</span></li>" for cls, label in legend)
    legend_list = f'<ul class="fig-legend">{items}</ul>' if items else ""
    return (f'<figure class="fig" id="fig-{name}"><svg class="plot" viewBox="0 0 {WIDTH} {number(height)}" '
            f'role="img" aria-labelledby="fig-{name}-t fig-{name}-d">'
            f'<title id="fig-{name}-t">{html.escape(title)}</title><desc id="fig-{name}-d">{html.escape(desc)}</desc>'
            f"{body}</svg>{legend_list}<figcaption>{math_text(caption)}</figcaption></figure>")


def log_ticks(low: int, high: int, step: int) -> list[int]:
    return list(range(low, high + 1, step))


def log10(v: float) -> float:
    return math.log10(v)
