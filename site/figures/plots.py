"""The pictures of functions. Each figure has the functions it shows next to it, at module level, so that
`test_figures.py` can check what the picture claims.
"""

import math

from figures.svg import WIDTH, Plot, figure, log10, text

# ---- subgradients at a kink ----


def kinked(x: float) -> float:
    return abs(x) + x * x / 4


SLOPES = (-0.6, 0.2, 0.8)  # subgradients of `kinked` at 0, whose subdifferential is [-1, 1]


def subgradients() -> str:
    p = Plot((-2.4, 2.4), (-1.5, 3), 230, top=4)
    p.xaxis(name="y")
    p.yaxis()
    styles = ("line2", "line3 dash", "line2 dots")
    for u, cls in zip(SLOPES, styles):
        p.curve(lambda y: u * y, cls)
    p.curve(kinked, "curve")
    p.dot((0, 0))
    p.text((1.55, kinked(1.55)), "f", "end", dx=-6, dy=-4)
    p.text((0, 0), "x = 0", "start", dx=5, dy=18, cls="tick")
    return figure(
        "subgradients", "Three supporting lines of a convex function at a kink",
        "The graph of f(y) = |y| + y^2/4 has a kink at 0. Three lines through the point (0, f(0)) with slopes "
        "-0.6, 0.2 and 0.8 all lie below the graph.",
        str(p), 238,
        "Here $f(y) = \\lvert y \\rvert + y^2/4$ and $\\partial f(0) = [-1, 1]$: each slope $u$ in this interval gives a line "
        "$y \\mapsto f(0) + uy$ that nowhere lies above $f$.",
        [("curve", "$f$"), ("line2", "$u = -0.6$"), ("line3 dash", "$u = 0.2$"), ("line2 dots", "$u = 0.8$")])


# ---- the conjugate as the largest gap ----


def smooth(x: float) -> float:
    return x * x / 2 + 0.5


SLOPE = 1.5


def conjugate_of_smooth(u: float) -> float:
    """`sup_x (u x - smooth x)`, attained at `x = u`."""
    return u * u / 2 - 0.5


def conjugate() -> str:
    u, at = SLOPE, SLOPE
    value = conjugate_of_smooth(u)
    p = Plot((-1.6, 3.2), (-1.3, 4.2), 250, top=4)
    p.xaxis(name="x")
    p.yaxis()
    p.curve(lambda x: u * x, "line2")
    p.curve(lambda x: u * x - value, "line3 dash")
    p.curve(smooth, "curve")
    p.segment((at, smooth(at)), (at, u * at), "gap")
    p.dot((at, smooth(at)))
    p.dot((at, u * at), "dot2")
    p.dot((0, -value), "dot3")
    p.text((at, u * at), "f*(u)", "end", dx=-4, dy=-10)
    p.text((0, -value), "−f*(u)", "end", dx=-9, dy=5)
    p.text((-1.1, smooth(-1.1)), "f", "end", dx=-7)
    return figure(
        "conjugate", "The conjugate is the largest gap between a line and the function",
        "A convex parabola f, the line through the origin with slope 1.5, and a parallel line that touches f "
        "from below. The vertical distance between the line and f is largest where the parallel line touches; "
        "that distance is f*(1.5), and the lower line meets the vertical axis at -f*(1.5).",
        str(p), 258,
        "For $f(x) = x^2/2 + 1/2$ and $u = 3/2$, the line $x \\mapsto ux$ rises most above $f$ at $x = u$, by "
        "$f^{*}(u) = 5/8$. Lowered by that much, it supports $f$ there.",
        [("curve", "$f$"), ("line2", "$x \\mapsto ux$"), ("line3 dash", "$x \\mapsto ux - f^{*}(u)$"),
         ("gap", "largest gap")])


# ---- the value of a linear program ----

# the linear program of `Examples/LinearProgram.lean`; the first entry of `LP_B` is varied
LP_A = ((2, 3), (1, 3), (0, 1))
LP_B = (36, 24, 8)
LP_C = (30, 60)
LP_Y = (10, 10, 0)  # the dual solution for `LP_B`


def lp_value(s: float) -> float:
    """The optimal value of `min -c x`, `A x <= (s, 24, 8)`, `x >= 0`, by trying all vertices."""
    rows = [*zip(LP_A, (s, *LP_B[1:])), ((-1, 0), 0), ((0, -1), 0)]
    best = math.inf
    for i, ((a, b), r) in enumerate(rows):
        for (c, d), t in rows[i + 1:]:
            det = a * d - b * c
            if not det:
                continue
            x, y = (r * d - b * t) / det, (a * t - r * c) / det
            if all(u * x + v * y <= w + 1e-9 for (u, v), w in rows):
                best = min(best, -(LP_C[0] * x + LP_C[1] * y))
    return best


def lp_dual_bound(s: float) -> float:
    """The value of the dual point `-y` of the standard form for the supplies `(s, 24, 8)`."""
    return -(LP_Y[0] * s + LP_Y[1] * LP_B[1] + LP_Y[2] * LP_B[2])


def lp_value_function() -> str:
    p = Plot((-10, 62), (-860, 60), 240, top=4, left=4)
    p.yaxis((-200, -400, -600, -800), at=0)
    p.xaxis((12, 24, 36, 48, 60), at=0)
    p.curve(lp_dual_bound, "line2 dash", 0, 60)
    p.curve(lp_value, "curve", 0, 60, n=600)
    p.segment((36, 0), (36, lp_value(36)), "guide")
    p.dot((36, lp_value(36)))
    p.text((36, lp_value(36)), "(36, −600)", "start", dx=2, dy=-12, cls="tick")
    p.text((62, 0), "s", "end", dy=-7, cls="tick")
    return figure(
        "lp-value", "The value function of a linear program and its supporting line",
        "The optimal value v(s) of a minimization as a function of the supply s is convex and piecewise "
        "linear. The line -10 s - 240 given by the dual solution lies below it everywhere and touches it "
        "around s = 36.",
        str(p), 266,
        'The <a href="Examples/LinearProgram.lean">linear program of the example</a> with'
        " $s$ hours of sawing, as a "
        "minimization: $v(s)$ is minus the largest profit. The dual solution for $s = 36$ stays feasible for "
        "every $s$, so it bounds $v$ from below (weak duality) and is exact near $36$.",
        [("curve", "$v(s)$"), ("line2 dash", "$-10s - 240$, from the dual solution")])


# ---- the Moreau envelope ----

LOW, HIGH = -2.0, 0.5  # the slopes of the kinked function below
GAMMA, CENTRE = 3.0, 3.0


def wedge(y: float) -> float:
    return max(LOW * y, HIGH * y)


def wedge_prox(x: float, gamma: float) -> float:
    if x > gamma * HIGH:
        return x - gamma * HIGH
    if x < gamma * LOW:
        return x - gamma * LOW
    return 0.0


def wedge_envelope(x: float, gamma: float = GAMMA) -> float:
    p = wedge_prox(x, gamma)
    return wedge(p) + (p - x) ** 2 / (2 * gamma)


def moreau() -> str:
    p_at = wedge_prox(CENTRE, GAMMA)
    value = wedge_envelope(CENTRE)
    p = Plot((-3, 5.2), (-0.5, 3.6), 240, top=4)
    p.xaxis(name="y")
    p.yaxis()
    p.curve(wedge, "curve")
    p.curve(wedge_envelope, "line2")
    p.curve(lambda y: wedge(y) + (y - CENTRE) ** 2 / (2 * GAMMA), "line3 dash")
    p.segment((CENTRE, 0), (CENTRE, value), "guide")
    p.segment((p_at, value), (CENTRE, value), "guide")
    p.segment((p_at, 0), (p_at, value), "guide")
    p.dot((p_at, value), "dot3")
    p.dot((CENTRE, value), "dot2")
    p.text((CENTRE, 0), "x", dy=17)
    p.text((p_at, 0), "p", dy=17)
    p.text((-1.55, wedge(-1.55)), "f", "start", dx=6)
    return figure(
        "moreau", "A convex function, its Moreau envelope and a proximal point",
        "A kinked function f, its smooth Moreau envelope below it with the same minimizer 0, and for x = 3 the "
        "function y to f(y) + (y - x)^2 / 6, whose minimum is at p = 1.5. Its minimal value is the value of the "
        "envelope at x.",
        str(p), 248,
        "Here $f(y) = \\max(-2y, y/2)$ and $\\gamma = 3$. The minimizer of $y \\mapsto f(y) + (y - x)^2/(2\\gamma)$ "
        "is $p = \\operatorname{prox}_{\\gamma f} x = 3/2$ for $x = 3$, and the minimum is $e_{\\gamma} f(x)$.",
        [("curve", "$f$"), ("line2", "$e_{\\gamma} f$"), ("line3 dash", "$y \\mapsto f(y) + (y - x)^2/(2\\gamma)$"),
         ("dot2", "$e_{\\gamma} f(x)$"), ("dot3", "the minimum, at $p$")])


# ---- soft thresholding ----

THRESHOLD = 1.0


def soft(x: float, gamma: float = THRESHOLD) -> float:
    """`ConvexAnalysis.softThreshold`."""
    return x - max(-gamma, min(x, gamma))


def soft_threshold() -> str:
    p = Plot((-3, 3), (-2.4, 2.4), 230, top=4)
    p.rect((-THRESHOLD, -2.4), (THRESHOLD, 2.4), "area")
    p.xaxis((-1, 1), ("−γ", "γ"), name="x")
    p.yaxis()
    p.curve(lambda x: x, "line2 dash")
    p.curve(soft, "curve", n=600)
    return figure(
        "soft-threshold", "Soft thresholding, the proximal map of the absolute value",
        "The graph of the proximal map of gamma |x|: zero on the interval from -gamma to gamma, and outside of "
        "it the identity moved towards zero by gamma.",
        str(p), 238,
        "$\\operatorname{prox}_{\\gamma |\\cdot|} x$ is $0$ for $|x| \\le \\gamma$ and moves every other $x$ towards "
        "$0$ by $\\gamma$. This sets small entries to exactly zero, which is why $\\ell_1$ penalties give sparse "
        "solutions.",
        [("curve", "$\\operatorname{prox}_{\\gamma |\\cdot|}$"), ("line2 dash", "identity"),
         ("area", "mapped to $0$")])


# ---- ISTA, FISTA, V-FISTA ----

# minimize f(x) + g(x), f(x) = sum d_i (x_i - a_i)^2 / 2, g = WEIGHT * l1-norm
DIM = 40
MU, LIP = 0.01, 1.0
WEIGHT = 0.02
DIAG = tuple(MU * (LIP / MU) ** (i / (DIM - 1)) for i in range(DIM))
TARGET = tuple((-1) ** i * (1 + (i % 5) / 2) for i in range(DIM))
STEPS = 200


def objective(x) -> float:
    return sum(d * (v - a) ** 2 / 2 + WEIGHT * abs(v) for d, v, a in zip(DIAG, x, TARGET))


def prox_step(y):
    return [soft(v - d * (v - a) / LIP, WEIGHT / LIP) for d, v, a in zip(DIAG, y, TARGET)]


MINIMIZER = tuple(soft(a, WEIGHT / d) for d, a in zip(DIAG, TARGET))


def runs() -> dict[str, tuple[list[float], list[float]]]:
    """For each method the errors `F(x_k) - F*`, `k = 0..STEPS`, and the bounds, `k = 1..STEPS` with a
    dummy value at 0: `ista_rate`, `fista_rate_beckTeboulle`, `vfista_sub_le` of the library."""
    start = [0.0] * DIM
    best = objective(MINIMIZER)
    dist = sum((a - b) ** 2 for a, b in zip(start, MINIMIZER))
    out = {}

    x, errors = start, [objective(start) - best]
    for _ in range(STEPS):
        x = prox_step(x)
        errors.append(objective(x) - best)
    out["ista"] = errors, [math.inf] + [LIP * dist / (2 * k) for k in range(1, STEPS + 1)]

    x = y = start
    t, errors = 1.0, [objective(start) - best]
    for _ in range(STEPS):
        new = prox_step(y)
        next_t = (1 + math.sqrt(1 + 4 * t * t)) / 2
        y = [n + (t - 1) / next_t * (n - o) for n, o in zip(new, x)]
        x, t = new, next_t
        errors.append(objective(x) - best)
    out["fista"] = errors, [math.inf] + [2 * LIP * dist / (k + 1) ** 2 for k in range(1, STEPS + 1)]

    x = y = start
    beta = (1 - math.sqrt(MU / LIP)) / (1 + math.sqrt(MU / LIP))
    errors = [objective(start) - best]
    for _ in range(STEPS):
        new = prox_step(y)
        y = [n + beta * (n - o) for n, o in zip(new, x)]
        x = new
        errors.append(objective(x) - best)
    first = errors[0] + MU / 2 * dist
    out["vfista"] = errors, [(1 - math.sqrt(MU / LIP)) ** k * first for k in range(STEPS + 1)]
    return out


FLOOR = -8  # the lower end of the axis; smaller errors are not drawn


def rates() -> str:
    p = Plot((0, STEPS), (FLOOR, 3), 270, top=18, left=40, width=WIDTH - 50)
    for e in range(FLOOR, 3, 2):
        p.segment((0, e), (STEPS, e), "grid")
        p.text((0, e), f"10^{{{e}}}".replace("-", "−"), "end", dx=-5, dy=4, cls="tick")
    p.segment((0, FLOOR), (0, 3), "axis")
    p.xaxis((0, 50, 100, 150, 200), at=FLOOR)
    p.text((STEPS, FLOOR), "iteration k", "end", dy=34, cls="tick")
    styles = {"ista": ("curve", "dot"), "fista": ("line2", "dot2"), "vfista": ("line3", "dot3")}
    for name, (errors, bounds) in runs().items():
        line, mark = styles[name]
        for values, cls, first in ((errors, line, 0), (bounds, line + " bound", 1)):
            p.path([(k, log10(values[k])) for k in range(first, STEPS + 1) if values[k] > 0], cls)
        for k in range(20, STEPS + 1, 40):
            if errors[k] > 10.0 ** FLOOR:
                shape_mark(p, name, (k, log10(errors[k])), mark)
    body = text(0, 11, "F(x_{k}) − min F", "start", "tick") + str(p)
    return figure(
        "rates", "Objective errors of ISTA, FISTA and V-FISTA with their proved bounds",
        "Error of the objective value against the iteration number on a logarithmic scale. ISTA is slowest, "
        "FISTA faster with oscillations, V-FISTA decreases linearly and fastest. Every error curve lies below "
        "its bound, mostly far below.",
        body, 326,
        "Computed for $F(x) = \\sum_i d_i (x_i - a_i)^2/2 + \\lambda \\lVert x \\rVert_1$ in $\\mathbb{R}^{40}$ with "
        "$d_i$ from $\\mu = 0.01$ to $L = 1$, start $0$, step $1/L$. Solid: the computed errors. Dashed, in the "
        "same colour: the bounds of <code>ista_rate</code>, <code>fista_rate_beckTeboulle</code> and <code>vfista_sub_le</code>. Errors below "
        "$10^{-8}$ are cut off. One example, not a comparison of the methods in general.",
        [("curve", "ISTA (circles)"), ("line2", "FISTA (squares)"), ("line3", "V-FISTA (triangles)"),
         ("line0 bound", "proved bound")])


def shape_mark(p: Plot, name: str, at, cls: str) -> None:
    x, y = p.x(at[0]), p.y(at[1])
    if name == "ista":
        p.dot(at, cls, 3.5)
    elif name == "fista":
        p.items.append(f'<path class="{cls}" d="M{x - 3.5:.1f},{y - 3.5:.1f}h7v7h-7z"/>')
    else:
        p.items.append(f'<path class="{cls}" d="M{x:.1f},{y - 5:.1f}l4.5,8h-9z"/>')


# ---- an interval Newton step ----

BOX = (1.0, 2.0)
MID = 1.5


def root_function(x: float) -> float:
    return x * x - 2


SLOPE_SET = (2 * BOX[0], 2 * BOX[1])  # encloses the slopes x + y of `root_function` on `BOX`


def newton_set() -> tuple[float, float]:
    """`{x0 - f(x0) / a : a in SLOPE_SET}`."""
    return tuple(sorted(MID - root_function(MID) / a for a in SLOPE_SET))


def interval_newton() -> str:
    low, high = newton_set()
    at = (MID, root_function(MID))
    p = Plot((0.85, 2.15), (-1.15, 2.25), 250, top=4, left=4)
    p.rect((low, -1.15), (high, 0.55), "area")
    p.xaxis()
    for a, cls in zip(SLOPE_SET, ("line2", "line3 dash")):
        p.curve(lambda x: at[1] + a * (x - MID), cls, 1.2, 1.8)
    p.curve(root_function, "curve", 0.95, 2.05)
    for x, label in zip(BOX, ("1", "2")):
        p.segment((x, -0.09), (x, 0.09), "curve")
        p.text((x, 0), label, dy=20, cls="tick")
    p.segment((MID, 0), at, "guide")
    p.dot(at, "dot2")
    p.text((MID, 0), "x_{0}", dx=12, dy=-6)
    p.text(((low + high) / 2, 0.55), "N", dy=-6)
    p.text((2.0, root_function(2.0)), "f", "start", dx=7)
    for x in BOX:
        p.segment((x, -1.0), (x + (0.03 if x == BOX[0] else -0.03), -1.0), "axis")
        p.segment((x, -0.93), (x, -1.07), "axis")
    p.segment((BOX[0], -1.0), (BOX[1], -1.0), "axis")
    p.text((1.75, -1.0), "X = [1, 2]", dy=-6, cls="tick")
    return figure(
        "interval-newton", "One interval Newton step for the square root of 2",
        "The graph of x^2 - 2 on the interval X from 1 to 2. From the point at x0 = 1.5 two lines with the "
        "smallest slope 2 and the largest slope 4 are drawn down to the axis. They cut out the interval N from "
        "1.375 to 1.4375, which lies inside X and contains the zero.",
        str(p), 258,
        "For $f(x) = x^2 - 2$ on $X = [1, 2]$ every slope lies in $[2, 4]$. The step from $x_0 = 3/2$ gives "
        "$N = [11/8, 23/16] \\subseteq X$, so $f$ has exactly one zero in $X$, and it lies in $N$.",
        [("curve", "$f$"), ("line2", "slope $2$"), ("line3 dash", "slope $4$"), ("area", "$N$")])


# ---- generalized gradients of -|x| ----


def vee(x: float) -> float:
    return -abs(x)


CLARKE = (-1.0, 1.0)  # the interval
LIMITING = (-1.0, 1.0)  # the two points
FRECHET: tuple = ()  # empty


def clarke_limiting() -> str:
    p = Plot((-2, 2), (-1.7, 0.5), 110, top=4)
    p.xaxis(name="x")
    p.yaxis()
    p.curve(vee, "curve")
    p.dot((0, 0))
    p.text((1.2, vee(1.2)), "f", "start", dx=7, dy=-3)
    rows = (("Fréchet", 140), ("limiting", 186), ("Clarke", 232))
    body = str(p)
    for label, y in rows:
        line = Plot((-2, 2), (-1, 1), 2, top=y - 1, left=80, width=250)
        line.xaxis()
        for t in (-1, 0, 1):
            line.segment((t, -4), (t, 4), "axis")
        if label == "limiting":
            for t in LIMITING:
                line.dot((t, 0), "dot2", 6)
        if label == "Clarke":
            line.segment((CLARKE[0], 0), (CLARKE[1], 0), "thick")
            for t in CLARKE:
                line.dot((t, 0), "dot3", 6)
        if label == "Fréchet":
            line.text((0, 0), "empty", dy=-9, cls="tick")
        body += text(4, y + 4, label, "start") + str(line)
    for t, label in ((-1, "−1"), (0, "0"), (1, "1")):
        body += text(80 + (t + 2) / 4 * 250, 254, label, cls="tick")
    return figure(
        "clarke-limiting", "Fréchet, limiting and Clarke subdifferential of -|x| at 0",
        "The graph of -|x|, and below three number lines of slopes: the Fréchet subdifferential at 0 is empty, "
        "the limiting subdifferential consists of the two points -1 and 1, Clarke's generalized gradient is the "
        "whole interval from -1 to 1.",
        body, 262,
        "For $f(x) = -|x|$ at $0$: no Fréchet subgradient; the limiting subdifferential is $\\{-1, 1\\}$, the "
        "limits of the slopes nearby; Clarke's generalized gradient is its convex hull $[-1, 1]$.")


# ---- Horst–Tuy, Theorem I.1 ----


def disk_value(x: float, y: float) -> float:
    """The function of `exists_concaveOn_closedBall_forall_not_isMinOn` on the closed unit disk."""
    if math.hypot(x, y) < 1 - 1e-12 or (x, y) == (1.0, 0.0):
        return 0.0
    return -(x + 1)


def horst_tuy() -> str:
    disk = Plot((-1.6, 1.6), (-1.25, 1.25), 200, top=4, left=42, width=256)
    ring = [(math.cos(2 * math.pi * i / 200), math.sin(2 * math.pi * i / 200)) for i in range(201)]
    disk.items.append('<path class="area" d="M' + " L".join(disk.point(q) for q in ring) + 'z"/>')
    disk.path(ring, "curve")
    disk.text((0, 0), "f = 0 inside")
    disk.dot((1, 0), "dot")
    disk.text((1, 0), "f(1) = 0", "start", dx=8, dy=4)
    disk.text((-0.7, 0.72), "f(z) = −(Re z + 1)", "start", dx=-58, dy=-28)
    plot = Plot((-math.pi - 0.3, math.pi + 0.3), (-2.45, 0.55), 160, top=232, left=34, width=WIDTH - 40)
    plot.xaxis((-math.pi, math.pi), ("−π", "π"), name="θ")
    plot.yaxis((-1, -2), ("−1", "−2"), at=-math.pi - 0.3)
    plot.segment((-math.pi - 0.3, -2), (math.pi + 0.3, -2), "guide")
    for a, b in ((-math.pi, -0.02), (0.02, math.pi)):
        plot.curve(lambda t: -(math.cos(t) + 1), "curve", a, b)
    plot.dot((0, -2), "hole")
    plot.dot((0, 0), "dot")
    plot.text((0, -2), "not attained", dy=18, cls="tick")
    body = str(disk) + text(34, 224, "f on the circle, z = e^{iθ}", "start", "tick") + str(plot)
    return figure(
        "horst-tuy", "A concave function on the disk without a minimum",
        "Top: the closed unit disk with value 0 inside and at the point 1, and value -(Re z + 1) elsewhere on the "
        "circle. Bottom: the values on the circle against the angle, going down to -2 as the angle tends to 0, "
        "but equal to 0 at angle 0.",
        body, 398,
        "The function is concave on the disk: every point strictly between two different points of the disk "
        "lies in the open disk, where $f$ takes its largest value $0$. On the circle it comes arbitrarily close to $-2$ near $z = 1$ "
        "and never reaches it.",
        [("curve", "the circle and the values on it"), ("dot", "value $0$"), ("hole", "limit that is not a value")])


# ---- Nocedal–Wright, Theorem 3.6 ----


def quartic(x: float) -> float:
    return x * x / 2 - x ** 4 / 4


def newton_direction(x: float) -> float:
    return -(x - x ** 3) / (1 - 3 * x * x)


def armijo_line(x: float, alpha: float, c1: float = 0.5) -> float:
    return quartic(x) + c1 * alpha * (x - x ** 3) * newton_direction(x)


def excess(x: float) -> float:
    """`f(x + p) - f(x) - f'(x) p / 2`, positive if the unit step violates the condition."""
    return quartic(x + newton_direction(x)) - armijo_line(x, 1.0)


START = 0.4


def armijo() -> str:
    step = newton_direction(START)
    top = Plot((-0.12, 1.25), (-0.07, 0.11), 180, top=18, left=44, width=WIDTH - 50)
    top.yaxis((0, 0.05, 0.1), at=0)
    top.xaxis((1,), ("α = 1",), at=-0.07)
    top.curve(lambda a: quartic(START + a * step), "curve", 0, 1.2)
    top.curve(lambda a: armijo_line(START, a), "line2 dash", 0, 1.2)
    top.segment((1, -0.07), (1, quartic(START + step)), "guide")
    top.segment((1, armijo_line(START, 1)), (1, quartic(START + step)), "gap")
    top.dot((1, quartic(START + step)))
    top.dot((1, armijo_line(START, 1)), "dot2")
    bottom = Plot((-0.03, 0.43), (0, 2.2), 110, top=252, left=44, width=WIDTH - 50)
    bottom.yaxis((0.75, 1.5), at=0)
    bottom.xaxis((0.2, 0.4), ("0.2", "0.4"), at=0)
    bottom.segment((0, 0.75), (0.43, 0.75), "guide")
    bottom.curve(lambda x: excess(x) / x ** 4, "line3", 0.01, 0.4)
    bottom.text((0.43, 0), "x", "end", dy=-7, cls="tick")
    body = (text(0, 11, "along the Newton step from x = 0.4", "start", "tick") + str(top)
            + text(0, 242, "excess at α = 1, divided by x^{4}", "start", "tick") + str(bottom))
    return figure(
        "armijo", "The unit Newton step fails the sufficient decrease condition with c1 = 1/2",
        "Top: the values of f along the Newton step from 0.4 and the line of the condition; at step length 1 "
        "the value lies above the line. Bottom: the excess divided by x^4 stays positive, above 0.75, as x "
        "tends to 0.",
        body, 384,
        "For $f(x) = x^2/2 - x^4/4$, the value $f(x + p)$ at the full Newton step lies above "
        "$f(x) + \\tfrac12 f'(x) p$. This happens at every $x \\in (0, 1/2]$: the excess is about $3x^4/4$ near the "
        "minimizer, so the step $1$ is never accepted.",
        [("curve", "$\\alpha \\mapsto f(x + \\alpha p)$"),
         ("line2 dash", "$f(x) + \\tfrac12 \\alpha f'(x) p$"), ("gap", "excess"), ("line3", "excess$/x^4$")])


# ---- Nesterov, Theorem 1.3.4 ----


def objective_nesterov(x: float) -> float:
    return -x


def constraint(x: float) -> float:
    return x * (x + 1) * (x - 1) ** 2


def auxiliary(x: float, t: float) -> float:
    """`f0 + F / t` with the logarithmic barrier `F = -log(-f1)`, on `(-1, 0)`."""
    return objective_nesterov(x) - math.log(-constraint(x)) / t


def auxiliary_minimum(t: float) -> tuple[float, float]:
    a, b = -1 + 1e-12, -1e-12
    for _ in range(200):
        c, d = a + (b - a) / 3, b - (b - a) / 3
        if auxiliary(c, t) < auxiliary(d, t):
            b = d
        else:
            a = c
    return a, auxiliary(a, t)


TIMES = (3, 10, 100)


def barrier() -> str:
    top = Plot((-1.45, 1.7), (-0.75, 1.0), 150, top=18, left=4)
    top.rect((-1, -0.07), (0, 0.07), "area strong")
    top.xaxis()
    top.curve(constraint, "curve", n=400)
    for x, label in ((-1, "−1"), (0, "0"), (1, "1")):
        top.text((x, 0), label, dy=20, dx={-1: -11, 0: 8, 1: 0}[x], cls="tick")
    top.dot((1, 0), "dot2", 6)
    top.text((1, 0), "f* = −1 here", dy=-14)
    top.text((-0.6, 0), "feasible", dy=-10, cls="tick")
    bottom = Plot((-1.45, 0.45), (-1.15, 2.1), 180, top=208, left=4)
    bottom.xaxis((-1,), ("−1",))
    bottom.yaxis((1, 0, -1), ("1", "0", "−1"), at=-1.3)
    bottom.segment((-1.45, -1), (0.45, -1), "guide")
    for t, cls in zip(TIMES, ("curve", "line2 dash", "line3 dots")):
        bottom.curve(lambda x: auxiliary(x, t), cls, -0.9999999, -1e-7, n=2000)
        x, value = auxiliary_minimum(t)
        bottom.dot((x, value), {3: "dot", 10: "dot2", 100: "dot3"}[t])
    bottom.text((0.45, -1), "f* = −1", "end", dy=-6, cls="tick")
    body = (text(0, 11, "the constraint f_{1} ≤ 0", "start", "tick") + str(top)
            + text(0, 202, "f_{0} − log(−f_{1}) / t on (−1, 0)", "start", "tick") + str(bottom))
    return figure(
        "barrier", "The barrier method misses an isolated feasible point",
        "Top: the graph of x(x+1)(x-1)^2, at most 0 exactly on the interval from -1 to 0 and at the point 1. "
        "Bottom: the barrier functions on the interval for t = 3, 10, 100; their minimal values approach 0, not "
        "the optimal value -1.",
        body, 392,
        "Minimize $f_0(x) = -x$ subject to $f_1(x) = x(x+1)(x-1)^2 \\le 0$. The optimum $-1$ is at the isolated "
        "point $1$, but the barrier lives on $(-1, 0)$, where $f_0 > 0$: the minima of the auxiliary problems tend "
        "to $0$.",
        [("curve", "top: $f_1$; bottom: $t = 3$"), ("line2 dash", "$t = 10$"), ("line3 dots", "$t = 100$"),
         ("area strong", "the interval $[-1, 0]$"), ("dot2", "minima, and the point $1$")])


FIGURES = {
    "subgradients": subgradients,
    "conjugate": conjugate,
    "lp-value": lp_value_function,
    "moreau": moreau,
    "soft-threshold": soft_threshold,
    "rates": rates,
    "interval-newton": interval_newton,
    "clarke-limiting": clarke_limiting,
    "horst-tuy": horst_tuy,
    "armijo": armijo,
    "barrier": barrier,
}
