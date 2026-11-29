# Design decisions

This file records the choices that shape every statement in the library, with the reason for each.
Change a decision only on purpose, and record the change here.

## 1. Setting: real Hilbert spaces

Most results are stated for a real inner product space `H`
(`[NormedAddCommGroup H] [InnerProductSpace ℝ H]`), with `[CompleteSpace H]` where it is needed, for example for proximal
points and projections. Subgradients and dual variables are vectors of `H`, paired with `inner ℝ`.

Reason: this is the setting of the reference text (section 2), and it covers `ℝⁿ` as `EuclideanSpace ℝ (Fin n)`.
Optimization texts state their results for `ℝⁿ` or Hilbert spaces. A general dual pair (`E`, `E*`) would make every
statement carry a pairing, for little gain in the applications we target. Results that need no inner product, such as
convexity of the epigraph, are stated for real vector spaces.

## 2. Reference text

H. H. Bauschke, P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, 2nd ed., Springer
2017 (cited as [BC]). Declarations name the result they formalize in their docstring, in the form
`[BC, Theorem x.y]`, with the number checked against the book. For finite-dimensional results (KKT, linear programming) we also cite Rockafellar,
*Convex Analysis* (1970) [R], and Boyd–Vandenberghe, *Convex Optimization* (2004) [BV].

## 3. Extended real values: `EReal`

Functions of convex analysis take values in `EReal = [-∞, +∞]` (Mathlib's `EReal`, which is `WithBot (WithTop ℝ)`).
- Conjugates and infimal convolutions are suprema and infima, and `EReal` is a complete linear order, so `⨆` and `⨅`
  always exist.
- `+∞` encodes constraints: the indicator function `ι_C` is `0` on `C` and `⊤` outside.
- Mathlib's convention `⊥ + ⊤ = ⊥` differs from Rockafellar's `∞ - ∞ = +∞`. Most results assume properness (never `⊥`,
  somewhere finite), and then the convention does not matter. Results that depend on it say so.

Real valued functions `f : H → ℝ` enter by composition with the coercion `(↑) : ℝ → EReal`. Bridge lemmas connect our
notions with Mathlib's `ConvexOn ℝ s f`, so Mathlib's library for real valued convex functions stays usable.

## 4. Convexity of extended valued functions: via the epigraph

`ConvexAnalysis.ConvexFun f` means that the epigraph `{(x, t) : H × ℝ | f x ≤ t}` is convex, as in [BC, Def. 8.1] and
[R, Section 4]. Mathlib's `ConvexOn` needs a module structure on the codomain, which `EReal` lacks. Bridge:
`ConvexFun (fun x ↦ (f x : EReal)) ↔ ConvexOn ℝ univ f`.

## 5. Names

- All declarations live in the namespace `ConvexAnalysis`. We track Mathlib master, and a later Mathlib declaration with
  the same name must not break the build.
- Names follow Mathlib's naming convention (https://mathlib.org/contribute/naming.html).
- Where an open Mathlib PR already proposes a name, we use the same name, so that a later move to Mathlib needs few
  renames. Mathlib PR #45868 (subgradients along a pairing, open at the time of writing) uses `effectiveDomain`,
  `IsProper`, `HasSubgradientAt`, `subdifferential`.

## 6. Proof standards

- No `sorry`, no `axiom`, no `native_decide`. CI builds with `--wfail`, so any warning fails.
- `#print axioms` of the main theorems may show only `propext`, `Classical.choice`, `Quot.sound` (checked by CI).
- Code follows Mathlib's style guide (https://mathlib.org/contribute/style.html): lines of at most 100 characters,
  a module docstring in every file, a docstring on every definition and main theorem.
- Code taken or adapted from another library (for example optlib, Apache-2.0) names its source and authors in the file
  header.
