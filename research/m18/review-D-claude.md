# Review of M18-D (commits 992fbb8, e47d7e9): McCormick relaxations, spatial B&B, bilinear programs

Reviewer: independent Claude subagent. Nothing in the repository was modified.

## Summary verdict

- **No Lean statement is false or vacuous.** Every main theorem is correct as stated. All three
  convergence theorems, `isRun_mcCormick`, the envelopes in both forms, the gap results, the
  representation counterexample and Proposition IX.1 are applied to concrete data in
  `verify/NonVacuity.lean`. The hypotheses are satisfiable together.
- The definitions are the standard ones. `mcCormickLower` is exactly [HT, Prop. X.17] (with `a = l₁`, `b = l₂`):
  `max(b x + a y − a b, b̄ x + ā y − ā b̄)`. `mcCormickUpper` gives the two standard McCormick
  overestimators, `x y ≤ u₂x + l₁y − l₁u₂` and `x y ≤ l₂x + u₁y − u₁l₂`. `mcCormickTerm` takes `a·lower` for
  `a ≥ 0` and `a·upper` for `a < 0`, so it is `|a|` times the convex envelope of `±xy`.
  `mcCormickRelaxation` is the termwise sum. `mcCormickBound` is HT's `β(M) = min φ_M(M ∩ K)` with `sInf`.
- **Degenerate boxes** (`l₁ = u₁`) are handled correctly (`exists_eq_add_mul_sub`). The estimator then
  reduces to `l₁ y`, which is the envelope.
- **Diagonal terms `A i i`** are correct. For `a ≥ 0` the result is `max(2lx − l², 2ux − u²) ≤ x²` (valid, not the
  envelope, as the docstring says). For `a < 0` it is `a·((l+u)x − l u)`, the secant, which is the convex
  envelope of `a x²`. The gap for both is at most `|a|(u−l)²/4`. The envelope theorems correctly require `i ≠ j`.
- **`sInf ∅ = 0` junk value:** no theorem depends on it. `IsLowerBound` and `IsConsistent` quantify only over
  feasible points, and `point_mem` forces every selected node to be feasible. Boundedness below (needed for
  `csInf_le`/`le_csInf`) is proved from the continuity of `g` on the box, so `sInf` is never a junk value on
  feasible nodes. See finding 6 for a documentation nuance.
- **Citations:** all numbered [HT] citations were checked on the page images and are correct.
  - Section X.4.3 starts on p. 592. (SBC) is (94), on p. 592.
  - Prop. X.15 is on p. 594, Props. X.16 and X.17 on p. 596.
  - Algorithm X.6 is on pp. 597–599 and Prop. X.18 on p. 599, with its proof ending on p. 600.
  - Prop. IX.1 is on p. 449, in Section IX.1.1 (pp. 448–449). Note that the PDF offset is +11 there, not +9.

  The cross-reference slips claimed in FINDINGS and in the module docstring are all confirmed:
  - Step 0 and Step k.3 of Algorithm X.6 cite "Proposition X.19 (i) and Proposition X.20".
  - Prop. X.18 says "Algorithm X.5" and "problem (91)".
  - Its proof says "Proposition X.21" twice.

  One more instance was missed (finding 7).
- **Mathlib and duplication:** the local Mathlib (`07be4bec1`) has no McCormick relaxation, convex envelope or
  bilinear program (grep for `convexEnvelope`, "convex envelope", "McCormick", "bilinear program": no hits). The
  library has no other McCormick code. There is no `ConvexOn.sum` in Mathlib or in the library. There is a small
  overlap of argument with `SimplicialBranchAndBound` (finding 9).

## Findings

### 1. `BranchAndBound.mcCormickBound` and its scaffolding are tied to the bisection tree (severity: missing generality / API)

**Location:** `McCormick.lean` l. 682–830.

**Problem:**
- `mcCormickBound D g A a b p` is defined through `bisectionTree a b p`, so the bound exists only on the binary
  longest-edge tree.
- Item H (rectangular partitions, [HT, Ch. VII]) needs the same bound on other box trees. So does the
  Al-Khayyal–Falk splitting through the iteration point (four children, see [HT, p. 600]), which the docstring
  lists as not covered.
- Item E (αBB) will need exactly the same scaffolding a second time: `bddBelow_*`, `isLowerBound_*`,
  `isConsistent_*`, `isRun_*` and three convergence wrappers. The only differences are the relaxation and the gap
  constant (`α ∑ (uᵢ − lᵢ)²/4` instead of `∑|A i j|(uᵢ − lᵢ)(uⱼ − lⱼ)/4`).
- The library already has the corner-valued pattern for Lipschitz bounds: `lipschitzBoxBound f K B`, with
  `B : (ι → ℝ) × (ι → ℝ)`, is specialized to the tree in `BranchAndBound.lean` l. 1572 ff.

**Fix:**
- Define a box-level bound `relaxationBoxBound D (R : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) → ℝ) B := sInf (R B '' (Icc B.1 B.2 ∩ D))`.
  A McCormick-specific `mcCormickBoxBound D g A B` would also do.
- Prove `IsLowerBound`/`IsConsistent` once for any tree `S p = Icc (B p).1 (B p).2` inside `Icc a b`, from two
  hypotheses:
  - `R B y ≤ f y` on the box;
  - `f y − R B y ≤ ω (diam (Icc B.1 B.2))` with `ω → 0`.
- Then `mcCormickBound := relaxationBoxBound … ∘ bisectionTree a b`, and αBB in item E becomes one gap lemma plus
  instances.

### 2. Bridge to the library's quadratic-form notation (severity: missing API)

**Location:** `McCormick.lean`; DESIGN.md (new sentence "products enter as `∑ i, ∑ j, A i j * (x i * x j)`").

**Problem:**
- The quadratic programming files write quadratic forms as `v ⬝ᵥ G *ᵥ v` (`InteriorPointQP.lean` l. 210,
  `QuadraticProgramming`).
- The new file and DESIGN.md fix `∑ i, ∑ j, A i j * (x i * x j)`.
- With no bridge, a nonconvex QP cannot be fed to the McCormick B&B without a manual rewrite. Item E (αBB:
  Hessians, `x ⬝ᵥ Q *ᵥ x`) will hit the same gap.

**Fix:**
- Add `∑ i, ∑ j, A i j * (x i * x j) = x ⬝ᵥ A *ᵥ x`, provable by `simp [dotProduct, mulVec, Finset.mul_sum]; ring_nf`
  or similar.
- Mention in DESIGN.md that both forms are linked by this lemma, or pick one convention.

### 3. Representation dependence: the counterexample is the weakest possible one (severity: documentation / optional statement)

**Location:** `exists_mcCormickRelaxation_lt_convexEnvelope`, l. 649.

**Problem:**
- The counterexample `x₀x₁ − x₁x₀ = 0` relies on two cancelling terms. A reader may conclude that a "reasonable"
  representation (upper-triangular `A`, no cancellation) avoids the problem. It does not.
- Take `f = (x₀ − x₁)²` on `[0, 1]²`, written with `A = [[1, −2], [0, 1]]` and `g = 0`. Then `f` is convex, so it is
  its own convex envelope, and `f = 0` at the center. The McCormick relaxation is
  `max(0, 2x₀−1) + max(0, 2x₁−1) − 2·min(x₀, x₁)`, which is `−1` at `(1/2, 1/2)`.
- This equals the gap bound `∑|A i j|/4 · 1 = 1`, so it also shows that `sub_mcCormickRelaxation_le` is sharp.
- I computed this by hand and did not run it in Lean, because other Lean processes were running on the machine.

**Fix:**
- Optionally state this example in addition, or instead.
- In the docstring of `mcCormickRelaxation`, advise putting convex parts (in particular `A i i x i²` with
  `A i i > 0`) into `g`.

### 4. Bilinear vertex theorem: free generalization to biconcave functions (severity: missing generality, useful for item I)

**Location:** `exists_isMinOn_convexHull_prod`, l. 845.

**Problem:**
- The proof uses only two facts:
  - `x ↦ F(x, y)` is concave on `conv s` for each `y ∈ conv t`;
  - `y ↦ F(v', y)` is concave on `conv t` for `v' ∈ s`.
- The same proof therefore gives the result for any biconcave `F : E × F → ℝ` on `conv s × conv t`.
  - This is the polytope case of the setting of [HT, Prop. X.15], which the ROADMAP lists as left out. HT proves
    only "minimum on the boundary" for general compact convex sets.
  - It also covers HT's (BLP) form `px + y(Cx) + qy` directly.
- Also, HT says "vertices". The Lean statement gives points of the finite generating sets.

**Fix:**
- State `ConcaveOn`-in-each-variable as the main theorem and keep the bilinear one as a corollary.
- Optionally add a corollary with `s := (convexHull ℝ s).extremePoints ℝ`. That set is finite and a subset of
  `s`, and its convex hull is `conv s`. This gives "pair of vertices" literally.

**Proof simplification:** the two minimum-principle steps could use `ConcaveOn.exists_mem_isMinOn_convexHull`
from `ConcaveMinimization.lean`.

### 5. HT's Prop. X.18 conclusion on the incumbent points is not stated (severity: minor missing generality)

**Problem:**
- [HT, Prop. X.18] states that the incumbent points `(xᵏ, yᵏ)`, the best feasible points found so far, have
  accumulation points, and that all of them are optimal.
- `isMinOn_of_mapClusterPt_mcCormick` speaks of the cluster points of the *evaluated* points `x k`.
- The incumbent's statement follows: the incumbent point is some `x j(k)` with `j` nondecreasing. Either `j` is
  eventually constant, and then that point has the limit value, the minimum. Or `j → ∞`, and every cluster point
  is a cluster point of `x`. But it is not stated.

**Fix:** either add a remark in the docstring that this is what HT's statement says and why it follows, or add a
general `IsRun` lemma in `BranchAndBound.lean` with an `incumbentPoint`, if the library has one.

### 6. Junk value on infeasible nodes: the docstring wording is slightly off (severity: documentation)

**Location:** `mcCormickBound` docstring l. 682–686, module Implementation notes l. 101–103.

**Problem:**
- "harmless, since such nodes are never selected" is true: `point_mem` forces `sel k` to be feasible.
- But an `IsRun` may *keep* an infeasible node: `lt_of_notMem` only restricts deletions. Its junk bound `0` then
  takes part in the best-first condition `le_of_mem`.
- When the minimum is positive, this condition can fail, so a run that keeps infeasible nodes is excluded from
  `IsRun`. No theorem is affected, since `IsLowerBound`/`IsConsistent` never see infeasible nodes, and
  `bestFirstPrunedPartition` deletes them, as [HT, Algorithm X.6, Step k.3] does.

**Fix:** write, for example: "On a node without a feasible point it is the junk value `sInf ∅ = 0`. No theorem
depends on it: lower bounds and consistency concern feasible points only. Runs delete such nodes
(`bestFirstPrunedPartition` does, as Step k.3 of [HT, Algorithm X.6][HT]); a run that kept one would have to
respect its bound `0` in the best-first selection."

### 7. A further cross-reference slip in [HT, Section X.4.3] (severity: citation / FINDINGS)

**Location:** FINDINGS.md (new entry), module docstring l. 117–120, ROADMAP D.

**Problem:**
- On p. 600 (after the proof of X.18), HT write "The original version of Al-Khayyal and Falk (1983) proceeds
  like Algorithm X.5 with two modifications". This is a third reference to "Algorithm X.5" for X.6.
- Trivial: on p. 599 (end of Step k.5), "f(xᵏ, yᵏ) = α_k" should be `F`.
- Also: in FINDINGS, the cross-reference slips sit in parentheses inside a "weaker hypotheses" entry. FINDINGS has a
  section "Gaps and slips in proofs" (l. 174) with misprint precedents, which fits better.
- All other claims about the slips are correct.

**Fix:**
- Add the p. 600 instance (and "problem (91)" for (94), which is in the docstring but not in FINDINGS).
- Consider moving the slip sentence into the "Gaps and slips" section.

### 8. FINDINGS entry on Prop. X.18: fairness (severity: FINDINGS wording)

**Problem:**
- The entry says that convergence "needs only continuity of the non-bilinear part". Mathematically this is right,
  but two points should be stated so that it is not read as a surprise against HT:
  - **HT's own proof uses convexity only to get continuity.** It says "Since the functions f, g are convex on an
    open set containing R, we have continuity of F on R" and then uses compactness of `K ∩ R`. Convexity of `f`,
    `g`, `K` is what makes the bounding problems `(P_M)` convex programs. For nonconvex `g` the "McCormick bound"
    is itself a nonconvex global problem. The module docstring says this (l. 112–113); FINDINGS does not.
  - **The Lean theorem is stronger in some hypotheses and weaker in others.** It assumes best-first selection and
    longest-edge bisection. HT allow any bound-improving selection, several nodes refined per step, and any
    exhaustive subdivision. So "weaker hypotheses" holds for the problem data (`f`, `g`, `K`, the products) but
    not for the algorithm.

**Fix:** add one sentence to the FINDINGS entry:
"Horst–Tuy's proof uses the convexity of `f`, `g` only for their continuity; convexity is what makes the bounding
subproblems convex. The Lean theorem is for best-first selection and longest-edge bisection, a special case of
HT's bound-improving selection and exhaustive subdivision."

### 9. Overlap with `SimplicialBranchAndBound.lean` (severity: proof simplification / docking)

**Problem:**
- The new `IsLowerBound.isConsistent_of_uniformContinuousOn` (BranchAndBound l. 877) repeats the core argument of
  `SimplicialBranchAndBound.isConsistent_minBound` and the private `eventually_abs_sub_lt` (l. 695–728). The
  argument is: uniform continuity, `δ` against `ediam`, and lower bounds within `ε/2`.
- The new lemma does not apply to `minBound` as stated. `minBound` is the infimum over the whole node `S p`, not
  over `S p ∩ D`.

**Fix:**
- Generalize the hypothesis to lower bounds `c` of `f` on `S p ∩ E` for some `E ⊇ D` on which `f` is uniformly
  continuous. Concretely, replace `hf : UniformContinuousOn f D` by `hf : UniformContinuousOn f E`, `hDE : D ⊆ E`,
  and quantify `c` over `S p ∩ E`.
- Then `isConsistent_minBound` (`E` = the simplex) and `isConsistent_vertexBound` (through `IsConsistent.of_le`)
  follow, and the private lemma can go.
- Alternatively, leave this for the next docking pass, but record it.

### 10. The sum-of-convex helper duplicates an inline pattern (severity: proof simplification)

**Location:** private `convexOn_sum`, l. 588.

**Problem:**
- Neither Mathlib nor the library has a `ConvexOn.sum`.
- `KKT.lean` l. 339 already does this inline with
  `Finset.sum_induction _ (ConvexOn ℝ s) (fun _ _ h₁ h₂ ↦ h₁.add h₂) (convexOn_const 0 hs) …`.

**Fix:** either use `Finset.sum_induction` (and drop the private lemma), or make it a public `ConvexOn.sum` in a
basic file and use it in both places. It will be needed again in αBB.

### 11. Unlinked citations of McCormick and Al-Khayyal–Falk; HT X.16 attribution (severity: documentation)

**Location:** l. 45, 363–364, 384 (and the README row).

**Problem:**
- "McCormick (1976), Al-Khayyal–Falk (1983)" and "McCormick, Al-Khayyal–Falk" are plain text. AGENTS.md asks for
  doc-gen4 links. The bib keys exist and are linked only in `## References`.
- In the module docstring (l. 93–94), [HT, Prop. X.16] is credited as following "from Falk's theorem
  `convexEnvelope_pi_sum`". HT derive (i) from Theorem IV.8 (Falk) and (ii) from Theorem IV.9 (adding affine
  functions, the library's `convexEnvelope_add_affineMap`).
- The attribution itself is correct and does not claim unchecked numbers. McCormick (1976) introduced the
  estimators, and Al-Khayyal–Falk (1983) showed that they are the envelopes. This is consistent with HT p. 595
  ("cf. Al-Khayyal and Falk (1983)").

**Fix:**
- Write `[McCormick1976]`, `[AlKhayyalFalk1983]` (for example "McCormick [McCormick1976], Al-Khayyal–Falk
  [AlKhayyalFalk1983]").
- Name both Theorem IV.8/`convexEnvelope_pi_sum` and Theorem IV.9/`convexEnvelope_add_affineMap`.

### 12. Scaling claim in the `mcCormickTerm` docstring is unformalized (severity: minor missing API)

**Location:** l. 542–546.

**Problem:** the docstring asserts that `mcCormickTerm a …` is the convex envelope of `a x y`, but "the scaling is
not formalized".

**Fix:**
- Add `convexEnvelope_const_mul` to `ConcaveMinimization.lean`: for `0 ≤ c`,
  `convexEnvelope D (c • f) = c • convexEnvelope D f` on `D`. It takes a few lines through `convexMinorants`, and
  the case `c = 0` needs `D` convex.
- State `convexEnvelope_mul_fst_mul_snd : convexEnvelope R (fun w ↦ a * (w.1 * w.2)) z = mcCormickTerm a …`.
- αBB (item E) and HT X.16-type statements will want the scaling lemma as well.

### 13. Small points (severity: documentation)

- ROADMAP D gives the page range "Section X.4.3, pp. 592–600". The section runs to p. 601 (Fig. X.4). This is
  harmless.
- `[HT, Proposition X.17]` covers only the convex envelope. The concave versions are cited as "X.17 applied to
  `x (−y)`", which is correct. The docstring of `convexEnvelope_neg_fst_mul_snd` additionally credits the concave
  envelope to Al-Khayyal–Falk (1983). That is standard lore but unverified here; "the same argument" would be
  safer.
- Docstrings follow Mathlib's standard:
  - The module sections are in Mathlib's order.
  - Every public declaration has a docstring.
  - All [HT] citations have the `[HT, …][HT]` form.
  - All lines are ≤ 100 characters, checked on `McCormick.lean`, `BranchAndBound.lean` and `NonVacuity.lean`.
- The bib entries `McCormick1976` (Math. Program. 10(1), 147–175, doi 10.1007/BF01580665) and `AlKhayyalFalk1983`
  (Math. Oper. Res. 8(2), 273–286, doi 10.1287/moor.8.2.273) agree with what I know of these papers. I did not
  check them at Crossref.

## Priorities

1. Before item E: findings 1 (generic box/relaxation bound), 2 (bridge to `⬝ᵥ`/`*ᵥ`) and 12 (scaling lemma). They
   shape the API that E and H build on.
2. Cheap fixes now: 6, 7, 8, 11 (wording and FINDINGS), and 3 (docstring advice; the optional example).
3. Item I, or optional: finding 4 (biconcave/extreme-point version) and finding 5.
4. Docking pass: findings 9 and 10.
