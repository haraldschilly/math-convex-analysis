# Package M18-C: univariate Lipschitz optimization, Piyavskii–Shubert [HT, Sections XI.1, XI.2.1]

Read `research/m18/common-brief.md` first; its rules apply. Text: Horst–Tuy 3rd ed. (PDF in
`<local copies of the reference books>/`), Chapter XI, Section 1 ("Brief introduction into the global minimization of univariate Lipschitz
functions": saw-tooth covers, Theorem XI.1, Algorithms XI.1–XI.3, Proposition XI.1) and Section 2.1 ("Branch and bound
interpretation of Piyavskii's univariate algorithm", Proposition XI.2); about pp. 603–621. Extract with pdftotext
(the OCR mangles numerals: "XI.l" is XI.1, "XI.i" may be XI.1) and check every statement on the text. Original
papers: Piyavskii 1972 (USSR Comput. Math. Math. Phys.), Shubert 1972 (SIAM J. Numer. Anal.); both are already in
`docs/references.bib` (grep).

## Existing API (reuse)
- `BranchAndBound.lean`: the convergence theory of [HT, Theorem IV.3] for best-first branch and bound
  (`IsSubdivision`, `IsExhaustive`, `IsLowerBound`, `incumbent`, `IsRun`, consistency), Lipschitz functions on boxes,
  `Box` bisection. Its implementation notes say Piyavskii–Shubert is related but not formalized: read that paragraph.
- `GlobalComplexity.lean`: optimal complexity of Lipschitz minimization on `[0,1]ⁿ` (Nesterov 1.1.3, Sukharev,
  Novak), resisting oracles; Theorem XI.1 (no finite algorithm for the whole class) may follow from it or be close
  to it — compare before proving anything new.

## Content, in priority order
1. **Saw-tooth covers**: for `f : ℝ → ℝ` `L`-Lipschitz on `[a, b]` and points `x₁, …, x_k`, the lower envelope
   `F_k t = max_j (f x_j - L |t - x_j|)` is a minorant of `f` on `[a, b]`, its minimum over `[a, b]` is attained at
   one of the finitely many "teeth" and has the closed form between neighbouring points
   (`(f xᵢ + f xᵢ₊₁)/2 - L (xᵢ₊₁ - xᵢ)/2` at `(xᵢ + xᵢ₊₁)/2 + (f xᵢ - f xᵢ₊₁)/(2L)`); `min F_k ≤ min f ≤ min_j f x_j`.
2. **Piyavskii's algorithm** (Algorithm XI.3): the next point minimizes `F_k`; as a run predicate in the library's
   style (`IsPiyavskiiRun`), plus a computable version on sorted lists if cheap. **Convergence**: the lower bounds
   `min F_k` increase to `min f`, the incumbents decrease to `min f`, every cluster point of the evaluation points is a
   global minimizer, and with `L' > L` every global minimizer is a cluster point (read Proposition XI.2 and the
   remark after it exactly; check what HT assume). **Finite ε-termination**: the gap `min_j f x_j - min F_k` drops
   below any `ε > 0` after finitely many steps.
3. **One-step optimality** (Proposition XI.1) if it can be stated cleanly; otherwise say why left.
4. **The branch-and-bound interpretation** (Section XI.2.1): if Piyavskii's algorithm is an instance of
   `BranchAndBound.IsRun` with intervals as partition sets and the tooth minimum as the bound, derive part of item 2
   from the general theory instead of proving it twice; decide what is shorter and say so.
5. Optional: Theorem XI.1 (no algorithm solves the class in finitely many steps), if it is a corollary of
   `GlobalComplexity.lean`; the multivariate extension only as a remark.

## Non-vacuity
`verify/NonVacuity.lean`: a concrete run on, e.g., `f t = |t - 1/3|` or `sin` on `[0, 3]` with the first few points
computed, the tooth formula on concrete data, and the convergence theorem applied.

File: `LipschitzOptimization.lean` (or `PiyavskiiShubert.lean`). Mathlib search terms: Lipschitz global optimization,
Piyavskii, Shubert, saw-tooth.
Finish as in the common brief; tick item M18-C in ROADMAP; update the paragraph in `BranchAndBound.lean` that says
Piyavskii–Shubert is not formalized.
