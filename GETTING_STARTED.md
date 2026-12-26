# Getting started

This page is for readers who know the basics of Lean and Mathlib, and some optimization. It shows how to use the
library in your own project, how its statements are set up, and how to find a theorem.

If you prefer to read code first, open the worked examples. Each is one small problem, read from top to bottom:

| Example | What it shows |
|---|---|
| [`ConvexFunctions.lean`](Examples/ConvexFunctions.lean) | `ConvexOn` and `ConvexFun`, constraints, a subgradient, a conjugate, a proximal point |
| [`LinearProgram.lean`](Examples/LinearProgram.lean) | an optimal plan certified by dual prices; a bound for changed supplies; the standard form |
| [`Lasso.lean`](Examples/Lasso.lean) | the optimality condition with subgradients, soft thresholding, error bounds for ISTA and FISTA |
| [`NonlinearProgram.lean`](Examples/NonlinearProgram.lean) | a KKT point, LICQ, the second-order condition, a strict local solution, convergence of SQP |
| [`GlobalOptimization.lean`](Examples/GlobalOptimization.lean) | a nonconvex function: bounds for the minimum, the unique minimizer, the Piyavskii–Shubert method |

## Add the library to a project

You need [elan](https://github.com/leanprover/elan), which installs the right version of Lean. This `lakefile.toml` is
enough:

```toml
name = "myproject"
defaultTargets = ["MyProject"]

[[require]]
name = "ConvexAnalysis"
git = "https://github.com/haraldschilly/math-convex-analysis.git"
rev = "main"

[[lean_lib]]
name = "MyProject"
```

Then run, in the directory of the project:

```sh
lake update            # fetches the library and Mathlib, sets `lean-toolchain`
lake exe cache get     # downloads the compiled Mathlib
lake build
```

There is no download of compiled files for this library, only for Mathlib. If `MyProject.lean` imports the whole
library, the first `lake build` compiles all of it. This took 14 minutes with two threads. Later builds reuse the result.

**Do not list Mathlib in your `lakefile.toml`.** The library follows the `master` branch of Mathlib and is tested with one
commit, recorded in [`lake-manifest.json`](lake-manifest.json); [`lean-toolchain`](lean-toolchain) has the matching
version of Lean. With the file above, `lake update` takes over both. You can still import every Mathlib file.

**If your project already uses Mathlib,** your own entry wins over ours, and Lake gives no error. The library is then
compiled with a Mathlib and a Lean it was not tested with, and may fail to build. So either remove your entry, or set
its `rev` to the Mathlib commit in our `lake-manifest.json`. Your project then has to work with that Mathlib. If it
needs an older one, look for a commit of this library that used it:
`git log -p -- lean-toolchain lake-manifest.json`. There are no branches for older versions.

To keep your project from changing with the library, replace `rev = "main"` by the hash of a commit.

## Imports

`import ConvexAnalysis` gives you everything:

```lean
import ConvexAnalysis
```

A single file, such as `import ConvexAnalysis.Prox`, loads faster, and `lake build` then compiles only what that file needs.

All names are in the namespace `ConvexAnalysis`. These two lines open it and give you the notation `⟪x, y⟫_ℝ`:

```lean
open Set ConvexAnalysis
open scoped InnerProductSpace
```

## The setting

**The space** is a real Hilbert space `H`. Subgradients and gradients are vectors of `H`, not functionals.
- For `ℝⁿ` use `EuclideanSpace ℝ (Fin n)`, and write its points as `!₂[1, 2]`. The type `Fin n → ℝ` has the maximum
  norm in Mathlib, so it is not a Hilbert space.
- For `n = 1` use `ℝ` itself. There `⟪x, y⟫_ℝ` is `x * y` (`Real.inner_apply`).
- Linear programs and the boxes of global optimization do use `Fin n → ℝ`, with matrices and `*ᵥ`, `⬝ᵥ`.

**The values** of the functions of convex analysis lie in `EReal`, the real numbers with `⊤ = +∞` and `⊥ = -∞`. The value
`⊤` encodes a constraint: `convexIndicator C` is `0` on `C` and `⊤` outside. Three properties appear in many hypotheses:
- `ConvexFun f`: the epigraph of `f` is convex.
- `IsProper f`: `f` never takes the value `⊥`, and is less than `⊤` somewhere.
- `LowerSemicontinuous f`, from Mathlib.

**Real-valued functions** `f : H → ℝ` are used where the values are finite anyway: the smooth part of an objective,
nonlinear programs, line searches and trust regions, and global optimization. Convexity is then Mathlib's `ConvexOn`.
In a problem "smooth plus nonsmooth", such as the proximal gradient method, `f : H → ℝ` is the smooth part and
`g : H → EReal` the other one.

**Gradients** are separate functions `f' : H → H` with the hypothesis `HasGradientAt f (f' x) x`, and Hessians are maps
`H →L[ℝ] H`. `hasGradientAt_of_hasFDerivAt` turns a derivative computed in coordinates into a gradient; see
[`NonlinearProgram.lean`](Examples/NonlinearProgram.lean).

[`DESIGN.md`](DESIGN.md) gives the reasons for these choices, and the conventions topic by topic.

## Between `ConvexOn` and `ConvexFun`

| You have | You want | Use |
|---|---|---|
| `ConvexOn ℝ univ f` | `ConvexFun fun x ↦ (f x : EReal)` | `convexFun_coe_iff.2` |
| `ConvexOn ℝ s f` | `ConvexFun ((fun x ↦ (f x : EReal)) + convexIndicator s)` | `convexFun_coe_add_convexIndicator_iff.2` |
| `Convex ℝ C` | `ConvexFun (convexIndicator C)` | `convexFun_convexIndicator_iff.2` |

All three are equivalences, so `.1` goes back. For example:

```lean
theorem convexFun_sq : ConvexFun fun x : ℝ ↦ ((x ^ 2 : ℝ) : EReal) :=
  convexFun_coe_iff.2 even_two.convexOn_pow
```

Write the coercion around the whole real expression, `((x ^ 2 : ℝ) : EReal)`. Then the lemmas on real-valued functions
apply. The term `(x : EReal) ^ 2` is a different one.

To prove that a real-valued function has a subgradient, `hasSubgradientAt_coe_iff` leads back to real numbers:

```lean
example : HasSubgradientAt (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) (1 / 2) 0 := by
  rw [hasSubgradientAt_coe_iff]
  intro y
  -- the inner product of `ℝ` is multiplication
  rw [Real.inner_apply, abs_zero]
  linarith [le_abs_self y, abs_nonneg y]
```

## Find a theorem

- **Guess the name.** Names follow Mathlib's conventions: the conclusion comes first, then `of` and the hypotheses.
  `ConvexFun.lipschitzWith_prox` says that the proximal map of a convex function is Lipschitz. A theorem whose first
  hypothesis is `hf : ConvexFun f` can be used as `hf.lipschitzWith_prox`. Lemmas on Mathlib's predicates, such as
  `ConvexAnalysis.Convex.prox_convexIndicator_mem`, also work with this dot notation once `ConvexAnalysis` is open.
- **Ask Lean.** `exact?` searches the library together with Mathlib. It finds, for example, Fermat's rule
  (`IsProper.zero_mem_subdifferential_iff`) from its statement.
- **Search the [API documentation](https://dev.harald.schil.ly/math-convex-analysis/docs/)** by name. The page of
  each file starts with a summary of its main results.
- **Browse by topic.** The [README](README.md#contents) lists the files with their content.
- **Start from a book.** The docstrings cite results in the form `[BC, Theorem 5.5]`. In a copy of the repository,
  `grep -rn "BC, Theorem 5.5" ConvexAnalysis` finds the places. The keys, such as `BC` for Bauschke and Combettes, are in
  [`docs/references.bib`](docs/references.bib).
- **Follow the connections.** The [declaration map](https://dev.harald.schil.ly/math-convex-analysis/leanviz/) shows for
  each declaration what it uses and what uses it. The second list often leads to an application.
- **Look for a use.** [`verify/NonVacuity.lean`](verify/NonVacuity.lean) applies the main theorems of each file to concrete
  data. It is written as a check and not as an introduction, but it shows how hypotheses can be met.

Some statements differ from the book they cite, because the printed one is false or needs less.
[`FINDINGS.md`](FINDINGS.md) lists these.

## Cite the library

Please cite the technical report, and give the commit you used:

> H. Schilly, Claude (Opus 5.5 and 5.6), *Convex analysis and optimization in Lean 4*,
> [aiXiv:2611.03751](https://aixiv.online/abs/2611.03751).

For a single theorem, also cite the source named in its docstring. The library is available under the
[Apache 2.0 license](LICENSE).
