"""The dependency diagrams of the topic pages: which of a page's theorems use which.

`TOPICS` lists the nodes: a key, the declaration (without `ConvexAnalysis.`), the name in the box (`|`
breaks the line) and the anchor on the topic page. The edges are in `deps.json`, computed from the
declarations by `refresh_deps.py`; do not edit them by hand. An arrow from A to B says that the proof (or
statement) of B uses A, directly or through declarations that the diagram does not show; arrows that follow
from others are left out.

There is no diagram for convex functions, nonsmooth analysis and neural networks: their theorems there
hardly use each other.
"""

import html
import json
from pathlib import Path

from figures.svg import text

DEPS = Path(__file__).with_name("deps.json")

TOPICS = {
    "duality": ("duality", [
        ("fy", "inner_sub_le_fenchelConjugate", "Fenchel–Young|inequality", "fenchelyoung-inequality"),
        ("eq", "hasSubgradientAt_iff_fenchelConjugate_eq", "Fenchel–Young|equality case", "fenchelyoung-inequality"),
        ("fm", "ConvexFun.fenchelConjugate_fenchelConjugate_eq", "Fenchel–Moreau", "fenchelmoreau-theorem"),
        ("weak", "iSup_neg_fenchelConjugate_sub_le_iInf_add_comp", "Weak duality", "primaldual-optimality-conditions"),
        ("cert", "hasSubgradientAt_and_hasSubgradientAt_iff_dual_eq", "Primal–dual|optimality",
         "primaldual-optimality-conditions"),
        ("fr", "exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_zero_mem_strongRelativeInterior",
         "Fenchel–Rockafellar|(interiority)", "fenchelrockafellar-duality"),
        ("frc", "exists_neg_fenchelConjugate_sub_eq_iInf_add_comp", "Fenchel–Rockafellar|(continuity)",
         "fenchelrockafellar-duality"),
        ("frp", "exists_neg_fenchelConjugate_sub_eq_iInf_add_comp_of_isPolyhedralFun",
         "Fenchel–Rockafellar|(polyhedral)", "fenchelrockafellar-duality"),
        ("ab", "fenchelConjugate_add_eq_infimalConvolution_of_zero_mem_strongRelativeInterior",
         "Attouch–Brézis", "attouchbrézis-theorem"),
        ("sum", "subdifferential_add_comp_continuousLinearMap_of_zero_mem_strongRelativeInterior",
         "Subdifferential sum|and chain rule", "fenchelrockafellar-duality"),
    ]),
    "proximal": ("proximal-and-monotone-operators", [
        ("ex", "ConvexFun.exists_isProxAt", "Proximal points|exist", "proximal-points"),
        ("iff", "ConvexFun.prox_eq_iff", "p = prox x iff|x − p ∈ ∂f(p)", "proximal-points"),
        ("ne", "ConvexFun.norm_prox_sub_prox_sq_le_inner", "prox is firmly|nonexpansive", "proximal-points"),
        ("proj", "Convex.prox_convexIndicator_eq_iff", "Projection|theorem", "projection-theorem"),
        ("dec", "ConvexFun.prox_add_prox_fenchelConjugate", "Moreau|decomposition", "moreau-decomposition"),
        ("grad", "ConvexFun.hasGradientAt_moreauEnvelope", "Gradient of the|Moreau envelope", "moreau-envelope"),
        ("lip", "ConvexFun.lipschitzWith_gradient_moreauEnvelope", "Its gradient is|Lipschitz", "moreau-envelope"),
        ("mm", "ConvexFun.isMaximalMonotone_subdifferential", "∂f is maximally|monotone",
         "maximal-monotonicity-of-the-subdifferential"),
        ("minty", "IsMonotoneOp.isMaximalMonotone_iff_forall_resolvent_nonempty", "Minty’s theorem",
         "mintys-theorem-and-the-resolvent"),
        ("sum", "IsMaximalMonotone.add_of_zero_mem_strongRelativeInterior", "Sum of maximal|monotone maps",
         "sum-of-maximally-monotone-operators"),
        ("cyc", "isMaximalCyclicallyMonotone_iff_exists_eq_subdifferential", "Cyclic|monotonicity",
         "rockafellars-cyclic-monotonicity-theorem"),
        ("const", "ConvexFun.exists_eq_add_const_of_subdifferential_subset", "∂f determines f|up to a constant",
         "rockafellars-cyclic-monotonicity-theorem"),
    ]),
    "algorithms": ("algorithms", [
        ("ista", "ista_rate", "Proximal gradient|rate (ISTA)", "proximal-gradient-method-the-rate-of-the-values"),
        ("gd", "gradientDescent_rate", "Gradient descent|rate", "methods-at-a-glance"),
        ("pp", "proximalPoint_rate", "Proximal point|rate", "methods-at-a-glance"),
        ("fista", "fista_rate", "FISTA rate, general|weights", "fista-the-accelerated-rate"),
        ("bt", "fista_rate_beckTeboulle", "FISTA rate,|Beck–Teboulle", "fista-the-accelerated-rate"),
        ("dr", "IsMaximalMonotone.douglasRachford_exists_tendsto_toWeakSpace", "Douglas–Rachford,|operators",
         "forwardbackward-and-douglasrachford"),
        ("drf", "douglasRachford_exists_tendsto_toWeakSpace", "Douglas–Rachford,|functions",
         "forwardbackward-and-douglasrachford"),
        ("admm", "admm_exists_tendsto_toWeakSpace", "ADMM converges", "admm"),
        ("zou", "summable_inner_sq_div_norm_sq_of_wolfeConditions", "Zoutendijk’s|theorem", "zoutendijks-theorem"),
        ("grad", "tendsto_gradient_of_wolfeConditions", "Gradients tend|to 0", "zoutendijks-theorem"),
        ("bfgs", "bfgs_tendsto_of_strongConvexOn", "BFGS converges", "bfgs-global-and-superlinear-convergence"),
    ]),
    "nonconvex": ("nonconvex-analysis", [
        ("ts", "IsSemialgebraic.image_linearMap", "Tarski–Seidenberg", "the-tarskiseidenberg-theorem"),
        ("exp", "IsSemialgebraicEReal.exists_hasKLExponentAt_one_sub_inv", "KL exponents of|semialgebraic f",
         "semialgebraic-functions-have-the-kl-property"),
        ("kl", "IsSemialgebraicEReal.isKLFunction", "Semialgebraic f|is a KL function",
         "semialgebraic-functions-have-the-kl-property"),
        ("rates", "IsDescentSeqTo.rates", "Rates from the|KL exponent", "rates-from-the-exponent"),
        ("pg", "proxGrad_exists_tendsto_of_isSemialgebraic", "Proximal gradient|converges",
         "proximal-gradient-and-palm-for-semialgebraic-problems"),
        ("palm", "palm_exists_tendsto_of_isSemialgebraic", "PALM converges",
         "proximal-gradient-and-palm-for-semialgebraic-problems"),
    ]),
    "fixed-points": ("fixed-points-and-games", [
        ("brouwer", "exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional", "Brouwer", "brouwer-and-schauder"),
        ("schauder", "exists_isFixedPt_of_isCompact_of_convex", "Schauder", "brouwer-and-schauder"),
        ("tych", "exists_isFixedPt_of_isCompact_of_convex_of_locallyConvexSpace", "Tychonoff",
         "brouwer-and-schauder"),
        ("kkm", "IsKKMMap.iInter_nonempty_of_isCompact", "KKM lemma", "ky-fans-kkm-lemma"),
        ("fan", "exists_forall_le_of_lowerSemicontinuousOn_of_quasiconcaveOn", "Ky Fan’s minimax|inequality",
         "ky-fans-minimax-inequality"),
        ("vi", "exists_isVISolution_of_isCompact", "Variational|inequality, compact", "variational-inequalities"),
        ("vim", "exists_isVISolution_of_monotoneOn_of_isBounded", "Variational|inequality, monotone",
         "variational-inequalities"),
        ("kfg", "exists_mem_self_of_upperHemicontinuousOn_of_locallyConvexSpace", "Kakutani–Fan–|Glicksberg",
         "kakutanifanglicksberg"),
        ("kak", "exists_mem_self_of_isClosed_graph", "Kakutani", "kakutanifanglicksberg"),
        ("nash", "exists_isNashEquilibrium", "Nash equilibrium", "nashs-theorem"),
        ("ls", "exists_isFixedPt_or_exists_eq_smul", "Leray–Schauder|alternative",
         "nonlinear-alternative-of-leray-and-schauder"),
        ("pm", "exists_mem_Icc_eq_zero", "Poincaré–Miranda", "poincarémiranda-theorem"),
    ]),
    "newton": ("newton-interval-global", [
        ("brouwer", "exists_isFixedPt_of_isCompact_of_convex_of_finiteDimensional", "Brouwer",
         "interval-tests-exactly-one-zero-in-a-box"),
        ("kraw", "existsUnique_eq_zero_of_krawczyk_subset_interior", "Krawczyk test",
         "interval-tests-exactly-one-zero-in-a-box"),
        ("in", "existsUnique_eq_zero_of_intervalNewton_subset", "Interval Newton|test",
         "interval-tests-exactly-one-zero-in-a-box"),
        ("bb", "BranchAndBound.IsRun.exists_incumbent_sub_bound_le", "Branch and bound|stops",
         "convergence-of-branch-and-bound"),
        ("abb", "BranchAndBound.exists_incumbent_sub_bound_le_alphaBB", "αBB branch and|bound stops",
         "convex-underestimators-αbb"),
    ]),
}
# where a node's page is another topic than the diagram's
ELSEWHERE = {("newton", "brouwer"): "topics/fixed-points-and-games.html#brouwer-and-schauder",
             ("duality", "sum"): "topics/convex-functions.html#sum-and-chain-rule"}

BOX_W, BOX_H, GAP_X, GAP_Y, PAD = 160, 44, 34, 10, 4


def edges(topic: str) -> list[tuple[str, str]]:
    return [tuple(e) for e in json.loads(DEPS.read_text(encoding="utf-8"))["topics"][topic]]


def layout(keys: list[str], arrows: list[tuple[str, str]]) -> tuple[dict, dict]:
    """Where the boxes go and which way the arrows take: `(at, ways)`.

    `at` gives every node a column and a row: columns by the longest chain of arrows, each connected part
    below the one before, the nodes of a column in the order of their neighbours to the left. An arrow that
    spans more than one column gets a place of its own in each column it crosses, so that it runs between the
    boxes; `ways[a, b]` lists the nodes and places from `a` to `b`.
    """
    def depth(k: str) -> int:
        return max((depth(a) + 1 for a, b in arrows if b == k), default=0)

    column = {k: depth(k) for k in keys}
    for k in keys:  # a root moves next to its first use
        uses = [b for a, b in arrows if a == k]
        if uses and all(b != k for _, b in arrows):
            column[k] = min(column[c] for c in uses) - 1
    items, ways, steps = list(keys), {}, []
    for a, b in arrows:
        way = [a]
        for col in range(column[a] + 1, column[b]):
            place = f"{a}>{b}:{col}"
            items.append(place)
            column[place] = col
            way.append(place)
        ways[a, b] = [*way, b]
        steps += zip(ways[a, b], ways[a, b][1:])
    parents = {k: [a for a, b in steps if b == k] for k in items}
    near = {k: parents[k] + [b for a, b in steps if a == k] for k in items}
    seen: set = set()
    at: dict[str, tuple[int, float]] = {}
    top = 0.0
    for first in keys:
        if first in seen:
            continue
        part, todo = set(), [first]
        while todo:
            n = todo.pop()
            if n not in part:
                part.add(n)
                todo += near[n]
        seen |= part
        row: dict[str, float] = {}
        for col in sorted({column[k] for k in part}):
            here = [k for k in items if k in part and column[k] == col]
            # in the order of the mean row of the nodes that point here
            want = {k: sum(row[a] for a in parents[k]) / len(parents[k]) if parents[k] else 0.0 for k in here}
            here.sort(key=lambda k: (want[k], items.index(k)))
            for i, k in enumerate(here):
                row[k] = max(i, want[k]) if len(here) == 1 else i
        for k in part:
            at[k] = column[k], top + row[k]
        top += max(row.values()) + 1.35
    return at, ways


def figure(topic: str) -> str:
    page, nodes = TOPICS[topic]
    keys = [n[0] for n in nodes]
    arrows = edges(topic)
    at, ways = layout(keys, arrows)
    step_x, step_y = BOX_W + GAP_X, BOX_H + GAP_Y
    pos = {k: (PAD + c * step_x, PAD + r * step_y) for k, (c, r) in at.items()}
    width = max(x for x, _ in pos.values()) + BOX_W + PAD
    height = max(y for _, y in pos.values()) + BOX_H + PAD
    mark = f"dep-{topic}-head"
    out = [f'<defs><marker id="{mark}" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="8" markerHeight="8" '
           f'markerUnits="userSpaceOnUse" orient="auto"><path class="head" d="M0,0L8,4L0,8z"/></marker></defs>']
    into = {k: [a for a, b in arrows if b == k] for k in keys}
    for a, b in arrows:
        way = ways[a, b]
        x, y = pos[a][0] + BOX_W, pos[a][1] + BOX_H / 2
        d = f"M{x},{y:.0f}"
        for place in way[1:]:
            x1, y1 = pos[place][0], pos[place][1] + BOX_H / 2
            if place == b:  # several arrows into one box end at different heights
                sources = sorted(into[b], key=lambda k: pos[ways[k, b][-2]][1])
                y1 += (sources.index(a) - (len(sources) - 1) / 2) * 12
            d += f"C{x + 17},{y:.0f} {x1 - 17},{y1:.0f} {x1},{y1:.0f}"
            x, y = x1, y1
            if place != b:  # across the column
                x += BOX_W
                d += f"H{x}"
        out.append(f'<path class="edge" marker-end="url(#{mark})" d="{d}"/>')
    label_of = {n[0]: n[2].replace("|", " ") for n in nodes}
    for key, _, label, anchor in nodes:
        x, y = pos[key]
        lines = label.split("|")
        words = "".join(text(x + BOX_W / 2, y + BOX_H / 2 + 4.5 + (i - (len(lines) - 1) / 2) * 16, line)
                        for i, line in enumerate(lines))
        href = ELSEWHERE.get((topic, key), f"topics/{page}.html#{anchor}")
        out.append(f'<a href="{html.escape(href)}"><rect class="node" x="{x}" y="{y:.0f}" width="{BOX_W}" '
                   f'height="{BOX_H}" rx="6"/>{words}</a>')
    said = "; ".join(f"{label_of[b]} uses {', '.join(label_of[a] for a in into[b])}"
                     for b in keys if into[b])
    title = "Which of these theorems use which"
    return (f'<figure class="fig deps" id="fig-deps-{topic}"><div class="deps-scroll" tabindex="0" role="region" '
            f'aria-label="Dependency diagram, scrolls sideways on narrow screens">'
            f'<svg width="{width:.0f}" height="{height:.0f}" viewBox="0 0 {width:.0f} {height:.0f}" role="group" '
            f'aria-labelledby="fig-deps-{topic}-t fig-deps-{topic}-d"><title id="fig-deps-{topic}-t">{title}</title>'
            f'<desc id="fig-deps-{topic}-d">{html.escape(said)}.</desc>{"".join(out)}</svg></div>'
            f"<figcaption>An arrow from A to B: the Lean statement or proof of B uses A, possibly through steps not shown. "
            f"Arrows that follow from others are left out. The boxes link to the statements.</figcaption></figure>")
