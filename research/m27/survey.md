# Survey for M27: the KL property of semialgebraic functions, and rates under a KL exponent

Survey by a Claude agent, 2026-12-26. Statements on other projects come from reading their sources, not from building
them; sizes are estimates; the points in Section 4 are hand arguments to be confirmed in Lean. Attouch and Bolte (2009)
was not available. Priority: Google DeepMind's PaperLib already has the KL property of semialgebraic functions and the three
rate regimes, so nothing here is claimed as new.

Note (2026-12-26, after the reviews of package A): the list of PaperLib files in Section 1 is incomplete. For exponents and rates see
also `LinearRate` (relative error at the new point), `LojasiewiczExponent`, `MoreauKL`, `AnalyticKL` and `LocalKLConvergence`.
ReasBook has the KL property for real valued functions on its branch v4.32.2.

## 1. What exists

### Mathlib (our pin)
- **Present:** first-order definability, real closed fields, Sturm and Sturm–Tarski.
- **Not found:** semialgebraic sets, Tarski–Seidenberg, o-minimal structures, cell decomposition, Puiseux's theorem, curve selection, KL or Łojasiewicz inequalities, Hoffman's bound.
- **Open PRs:** #41112–#41116 (quantifier elimination criteria, dense linear orders), #42026 and #42190 (definable sets), #47659 and #47683 (root counting). None covers M27.

### Lean projects

| Project | License, Lean | Content | Use |
|---|---|---|---|
| `chrisflav/oka` (Hoshi, Koizumi, Merten), 60e2b61 | Apache-2.0, 4.32.0 | Tarski–Seidenberg, o-minimality on ℝ, monotonicity, growth, Łojasiewicz gradient inequality for polynomials. 14 files, 3,102 lines, only on Mathlib | **Adapt with attribution** |
| `google-deepmind/formal-papers` (PaperLib), a83cc06 | Apache-2.0, 4.37.0 | `SemialgebraicKL`, `DefinableKL`, `PolyhedralQuadraticKL`, `SeparableKL`, `PointwiseMinKL`, `DiscreteKLRate`. AI-written; its README warns of mistakes | Cite; compare statements; adapt single proofs |
| `TauCetiProject/TauCeti`, 7e5df54 | Apache-2.0, 4.38.0-rc2 | `OMinimalStructure`, monotonicity, cell decomposition, semialgebraic sets as an instance | Interface for a later general version |
| `optsuite/optlib` | Apache-2.0 | KL definition, block coordinate descent (from a search summary) | Already a reference |
| `AxiomMath/MMP`, `elazarg/UniformEquilibrium`, `KittySaya/Lean-ominimal` | Apache-2.0, MIT, MIT | Semialgebraic sets and CAD; curve selection; small o-minimal start | Fallback |
| `tonysf/lean-OMIN`, `jbaelaw/tarski-seidenberg-lean-…`, `YunusM235/O-Minimality`, `theominimalist/monotonicity` | **No license** | Tarski–Seidenberg, cells, monotonicity | Do not adapt |

**Why not depend on PaperLib or TauCeti.** These are import closures, so upper bounds on what is really used:

| Target | Lines imported |
|---|---|
| PaperLib `SemialgebraicKL` | about 126,000 |
| PaperLib `DefinableKL` | about 472,000 |
| PaperLib `DiscreteKLRate` | about 34,000 |
| TauCeti monotonicity | 3,845 |
| TauCeti cell decomposition | 8,555 |

Both have their own Mathlib pins, and con-leche and Tenet would have to check everything imported. PaperLib's limiting subdifferential also uses dual vectors and real-valued limits instead of our inner-product vectors and `EReal` limits.

**PaperLib uses axioms in places.** Its `megatheorem` command declares an axiom. The import closure of `OMinimalKL` contains such declarations in the Gabrielov/Miller file. I found none in the closures of `SemialgebraicKL`, `DefinableKL` or `DiscreteKLRate`, by text scan only.

### Rocq and Isabelle
From search summaries, not opened: quantifier elimination in `math-comp/real-closed`, `math-comp/cad` (LGPL-3.0), and virtual substitution and BKR in Isabelle's AFP. Useful for ideas only.

## 2. Routes to the KL property

| Route | Hardest step | New lines | Gain |
|---|---|---|---|
| (a) Full o-minimal theory | Cell decomposition | 8,000+ | No extra concrete problems without a further structure such as ℝ_exp |
| (b) Semialgebraic | Choice with noncompact fibres | 3,200–4,300 | Almost all standard examples |
| (c) Axiomatic structure, semialgebraic as instance | General φ; definability of derivatives or inverses | (b) + 1,000–1,500 | Same examples until ℝ_exp or ℝ_an is available |
| (d) Elementary classes | Hoffman's bound | 1,200–1,800 | Explicit exponent 1/2 and linear rates |

**Take (d), then (b).** They complement each other: (b) gives convergence for a large class with an unknown exponent, while (d) gives the exponent that yields a linear rate.

### Statement of (b)
For `f : EuclideanSpace ℝ (Fin n) → EReal` that is never `⊥` and has a semialgebraic graph: at every point with a limiting subgradient there is `θ ∈ [0,1)` such that `f` has KL exponent `θ`. Lower semicontinuity is not needed.

### Chain of lemmas for (b)
1. **Semialgebraic data.** The set of `(t, x, v)` with `‖x − x₀‖ ≤ 1`, `f x = f x₀ + t` and `v` a Fréchet subgradient at `x` is semialgebraic.
2. **Dichotomy.** By o-minimality on ℝ, small values `t > 0` either all occur or all fail to occur. The second case is trivial.
3. **Choice.** Choose a semialgebraic curve `(x(t), v(t))` with `‖v(t)‖ ≤ 2 · inf + t`. This is done *before* the exponent is fixed, because the exponent comes from the curve.
4. **Growth.** The coordinates are monotone and continuous near 0, with limits `q_i` and `|x_i(t) − q_i|^N ≤ t`.
5. **Curve lemma.** Let `γ` and `L` be continuous on `[a,b]`, with `f(γ s) = s` and `‖γ t − γ s‖ ≤ L t − L s` for `s ≤ t`. If each `γ s` has a Fréchet subgradient of norm at most `M`, then `b − a ≤ M (L b − L a)`.
6. **Contradiction.** If the exponent `1 − 1/(2N)` fails, apply step 5 on `[t/2, t]`. This gives `t/2 ≤ C t^(1 + 1/(2N))`, which is false for small `t`.
7. **Passage to the limit.** Go from Fréchet to limiting subgradients along sequences with `f(x_n) → f(x)`.

Step 5 avoids differentiating the curve. Step 3 is the one real gap in Oka, whose choice lemma covers only compact fibres. Coordinatewise choice should take 200–300 lines.

### Feasibility tests
- **Curve lemma (5) and final contradiction (6):** the first run reported a single error, a type ascription in a helper lemma, and none in these proofs. I fixed it but could not re-run, because other projects' Lean jobs ran throughout two further waits of about ten minutes each. Treat this as strong evidence, not as a finished proof.
- **Recursion steps for θ = 0 and θ ≤ 1/2, and the block-window lemma for separable sums:** written, never run.

### Problems covered by the PALM and proximal gradient theorems after E
Bounded iterates or a cluster point are still required, as now.
- least squares or polynomial loss with ℓ₁, ℓ₀, group or rank penalties;
- constraints given by polynomial equations and inequalities: sphere, Stiefel, sparsity, bounded rank;
- nonnegative and sparse matrix factorization, and other polynomial couplings.

Logistic loss and entropy are **not** semialgebraic; they need the deferred o-minimal version or a direct argument.

## 3. Rates under a KL exponent

**In the library:** convergence and finite length under KL (`HasKLPropertyAt.…_of_descent`), consumers in `PALM.lean`, a power-type criterion (`hasKLPropertyAt_of_rpow_le`), growth ⇒ KL for convex functions, and linear rates under Polyak–Łojasiewicz.

**Missing:** a predicate for the exponent, and every rate stated in terms of it.

### Statements to prove
Let `r k = f (x k) − f z`, with decrease constant `a`, relative error constant `b`, and `(f x − f z)^θ ≤ c‖u‖` near `z`. Then, eventually and while `r (k+1) > 0`:

`(a / (c²b²)) · r (k+1)^(2θ) ≤ r k − r (k+1)`.

| Exponent | Values | Iterates |
|---|---|---|
| θ = 0 | finite termination | finite termination |
| 0 < θ ≤ 1/2 | Q-linear, factor `(1+m)⁻¹` with `m = a/(c²b²)`, once `r ≤ 1` | R-linear |
| 1/2 < θ < 1 | `O(k^(−1/(2θ−1)))` | `O(k^(−(1−θ)/(2θ−1)))` |

For the proximal gradient method the library's constants are `a = (1 − γ₁L)/(2γ₁)` and `b = 1/γ₀ + L`.

### Sources

| Source | Result |
|---|---|
| Frankel–Garrigos–Peypouquet, arXiv:1405.1357 | Theorem 3: distance to the limit is `O(max(φ(r_{k−1}), √r_{k−1}))`. Theorem 4: the three regimes with variable parameters |
| Li–Pong, arXiv:1602.02915v6 | Definition 2.3 (exponent); Theorem 5.1 (linear rates) |
| Attouch–Bolte–Svaiter 2013 | Theorem 2.9 (convergence, already in the library). I found no rate theorem there |
| Attouch–Bolte 2009 | Theorem 2, known only through later papers |

## 4. Errors and gaps in the literature

These rest on my hand arguments. Confirm them in Lean before anything goes into `FINDINGS.md`.

1. **Bolte–Nguyen–Peypouquet–Suter (arXiv:1510.08234v3), Corollary 6 (ii): false as printed.**
   - Moderate growth of φ is required only on `(0, r₀)`, but the conclusion is global.
   - Counterexample: `f(x) = 100x` on `[0,1]`, `+∞` elsewhere, `φ(s) = 2(1 − e^(−s))`, `r₀ = 1`, constant `1/2`. The hypotheses hold, but at `x = 1` one gets `200e^(−100) < 1/2`.
   - Requiring moderate growth for all `s > 0` repairs it. This looks like a slip.
2. **Li–Pong, Theorem 3.1 (minimum of finitely many functions): unnecessary hypothesis.** Lower semicontinuity of the pieces suffices; continuity of `f` on `dom ∂f` is not needed. PaperLib already assumes only this.
3. **Li–Pong, Theorem 3.3 (separable sums): unnecessary hypotheses.** Lower semicontinuity should suffice instead of continuity on `dom ∂f_i`, and exponent 0 can be allowed.

**Traps for the formalization**
- Frankel et al. use the reverse convention: their exponent is `1 − θ`.
- `0^0` at `θ = 0`: state the inequality only for `f x > f z`.
- Raising the exponent needs `f x − f z ≤ 1` or a smaller neighbourhood.
- An error bound alone does not give KL for nonconvex functions (their Remark 29), nor for convex ones without moderate φ (their Theorem 28).
- Li–Pong's Sections 4–5 import Hoffman or Luo–Tseng bounds from other papers. That is where the work lies.
- Oka uses the sup norm on `Fin n → ℝ`; our spaces are Euclidean.

## 5. Work packages

### Now

**A. KL exponent and rates** — `KLExponent.lean`, `KLRates.lean`; 600–900 lines; low risk; no dependencies.
Sources: Li–Pong Definition 2.3 and Lemma 2.1; Frankel et al. Theorems 3–4 with constant parameters.
```lean
def HasKLExponentAt (f : H → EReal) (z : H) (θ : ℝ) : Prop :=
  (limitingSubdifferential f z).Nonempty ∧ ∃ c > 0, ∃ η > 0, ∀ᶠ x in 𝓝 z,
    f z < f x → f x < f z + (η : EReal) → ∀ u ∈ limitingSubdifferential f x,
      ((f x).toReal - (f z).toReal) ^ θ ≤ c * ‖u‖
theorem HasKLExponentAt.hasKLPropertyAt (h : HasKLExponentAt f z θ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    HasKLPropertyAt f z
```
- Monotonicity in `θ`; every `θ ∈ [0,1)` at noncritical points.
- The three regimes for sequences with (H1) and (H2).
- Corollaries for the proximal point method, proximal gradient and PALM.

**B. Calculus and exponent 1/2** — `HoffmanBound.lean`, `KLCalculus.lean`; 1,200–1,800 lines; medium risk; needs A. Split it: B1 first, then B2.
- **B1, calculus:** error bound with moderate φ ⇒ KL for convex functions (Bolte et al. Theorem 5 (ii), Corollary 6 corrected); finite minimum, separable sum, and composition with a surjective derivative (Li–Pong Theorems 3.1–3.3).
- **B2, classes:** Hoffman's bound; exponent 1/2 for convex quadratic plus polyhedral function, then least squares + ℓ₁; finite minima of these (parts of Li–Pong Corollaries 5.1–5.2).
- **Result:** local linear convergence of ISTA for the lasso.
```lean
theorem exists_hoffman_bound (a : ι → E) (b : ι → ℝ) (hne : {x | ∀ i, ⟪a i, x⟫ ≤ b i}.Nonempty) :
    ∃ κ ≥ 0, ∀ x, Metric.infDist x {x | ∀ i, ⟪a i, x⟫ ≤ b i} ≤ κ * ∑ i, max (⟪a i, x⟫ - b i) 0
```
- **Main risks:** Hoffman's bound, and the missing limiting-subdifferential rules for minima and surjective composition. My search for Hoffman in the library was by name only.

**C. Semialgebraic sets** — `Semialgebraic/{SignDiagram,Basic,Definable}.lean`; 1,600–2,200 lines; medium-low risk; independent of A and B.
Source: Tarski–Seidenberg (Attouch–Bolte–Svaiter Theorem 2.2), adapted from Oka with authors in each header.
```lean
theorem IsSemialgebraic.exists_option {S : Set (Option ι → ℝ)} (h : IsSemialgebraic S) :
    IsSemialgebraic {x | ∃ t, (fun o ↦ o.elim t x) ∈ S}
```
- **First step:** build the 14 Oka files against our pin. If the port exceeds about a week of agent work, stop and reconsider.
- **Before starting:** ask whether the Oka authors plan a Mathlib PR. That is for the author, not an agent.

**D. One-variable theory** — `Semialgebraic/{OneVariable,Choice}.lean`; 900–1,100 lines; medium risk; needs C.
- Finite unions of intervals, monotonicity, and growth `|h t|^N ≤ t`, all from Oka.
- New: semialgebraic choice without compactness.
```lean
theorem IsSemialgebraic.exists_choice {S : Set (ι ⊕ κ → ℝ)} (h : IsSemialgebraic S) :
    ∃ g : (ι → ℝ) → κ → ℝ, (∀ j, IsSemialgebraicFun fun x ↦ g x j) ∧
      ∀ x, (∃ y, Sum.elim x y ∈ S) → Sum.elim x (g x) ∈ S
```

**E. Semialgebraic functions are KL** — `SemialgebraicKL.lean`, one file in `Examples/`; 700–1,000 lines; medium risk; needs A and D.
Sources: Attouch–Bolte–Svaiter Section 2 and Examples 5.4–5.5; compare with PaperLib's `SemialgebraicKL`.
```lean
theorem IsSemialgebraicEReal.exists_hasKLExponentAt {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsSemialgebraicEReal f) {z} (hz : (limitingSubdifferential f z).Nonempty) :
    ∃ θ ∈ Set.Ico (0 : ℝ) 1, HasKLExponentAt f z θ
```
- Closure under sums, products, polynomial composition, indicators and partial infima.
- Instances: ℓ₀, ℓ₁, rank, sphere, polynomial constraints.
- Corollaries for proximal gradient and PALM, with rates from A.
- `NonVacuity.lean`: sparse least squares and a matrix factorization.

### Later
1. General o-minimal structures, with TauCeti's `OMinimalStructure` as the model. Wait to see what Mathlib adopts.
2. ℝ_an and ℝ_exp (Gabrielov, Wilkie), which would cover logistic loss and entropy. Very large.
3. KL ⇒ error bound for convex functions (Bolte et al. Theorem 5 (i)), which needs the subgradient flow, and their complexity result, Theorem 16.
4. Li–Pong Theorems 3.4–3.7 and 4.1: Moreau envelope, iPiano, partly smooth functions, Luo–Tseng.
5. Stratification and Morse–Sard for `ConservativeField.lean`.

**Cut:** if M27 must be short, do A and B only. If C stalls, A and B still stand as a finished milestone, and D and E move to later.
