# Review of paper v1.8

Reviewed: `paper/paper.tex` at commit `d609365`, against the library at `9d0e6e8`. I found no false theorem in the new section. The serious findings are about credit to the literature and to other projects.

## Findings

### 1. Faces: the literature credit is wrong (severe)

**Place:** "What the formalization shows about the literature", paragraph "Weaker hypotheses": "For all of these except the faces this is known from Luan, Yao and Yen".

**Evidence:** The faces are in that paper too (arXiv:1705.06892v1).
- Theorem 2.4 says that a generalized polyhedral convex set in a locally convex Hausdorff space has finitely many faces, and that the nonempty ones are exposed.
- Its proof describes each face by turning inequalities into equations, so the faces of a polyhedral set are polyhedral.
- Theorem 2.6 characterizes such sets by the finiteness of their faces.

**Replacement:** "All of this is known in locally convex Hausdorff spaces from Luan, Yao and Yen~\cite{LuanYaoYen2018} (for the faces, their Theorem~2.4)."

The last entry of `FINDINGS.md`, which covers the faces, needs the same credit.

### 2. Primal attainment: "we know no source" is wrong, a source exists (severe)

**Place:** same paragraph: "For primal attainment with two polyhedral functions in Hilbert spaces we know no source, but did not search systematically."

**Evidence:** N. N. Luan and J.-C. Yao, *Generalized polyhedral convex optimization problems*, J. Global Optim. 75 (2019), 789–811, doi:10.1007/s10898-019-00763-4, arXiv:1709.10227 (numbers from v1).
- Theorem 3.1: a solution exists iff the objective is bounded below on the nonempty feasible set.
- Theorem 5.3: if the primal or the dual problem has a solution, both have one and the values agree.
- Theorem 5.7: if both are feasible, both have solutions, with no gap.

Apply this on $H \times K$ to $f(x) + g(y)$ and the graph of $A$. The graph is a closed subspace, hence generalized polyhedral. The result is the library's statement for a feasible primal problem. The library adds only the infeasible case, with value $+\infty$.

**Replacement:** "Primal attainment with two polyhedral functions follows, if the primal problem is feasible as well, from Theorem~5.7 of Luan and Yao~\cite{LuanYao2019}, applied on $H \times K$ to $f(x) + g(y)$ and the graph of $A$."

Add the bibliography entry. In `FINDINGS.md`, correct the sentence "For the two statements on conjugates we know no source".

### 3. Fact 15.25: the claimed novelty is too broad for two polyhedral functions (severe)

**Place:** same paragraph: "what the library adds is infinite dimension and, for a polyhedral $g$, the value $-\infty$ of $f$."

**Evidence:** For two polyhedral functions, infinite dimension is not new.
- Theorem 4.17 of Luan, Yao and Yen has the subdifferential sum rule without a qualification for a polyhedral and a generalized polyhedral function.
- Theorems 5.3 and 5.7 of Luan and Yao give the duality with attainment.

**Replacement:** "For one polyhedral function the library adds infinite dimension and the value $-\infty$ of $f$. For two, infinite dimension is not new: the sum rule is~\cite[Theorem~4.17]{LuanYaoYen2018}, and duality with attainment follows from~\cite[Theorems~5.3 and~5.7]{LuanYao2019}."

Make the same change in `FINDINGS.md`.

### 4. "Which we found nowhere else" is too strong (medium to severe)

**Place:** "Polyhedral convexity in other projects": "among them the calculus with one polyhedral term, which we found nowhere else, and Theorems 18.6, 20.4 and 20.5, which are missing here."

**Evidence:** The narrow claim holds as far as I searched. I found the sum rule, conjugate formula and Fenchel duality for one polyhedral and one general convex function only in ReasBook (its Theorems 20.1, 23.8 and 31.1). PaperLib at `a83cc06` has close relatives:
- `fenchelConjugate_comp_linear_eq_sInf` and `exists_adjoint_eq_fenchelConjugate_comp_linear`: $(h \circ K)^*$ with attainment for polyhedral $h$, assuming only that the domain meets the range.
- `ProperCone.HasMixedPrimalSlater.dualOptVal_eq_primalOptVal`: conic duality where only the non-orthant cone needs an interior point.
- `HasRefinedSlater.primalOptVal_eq_dualOptVal`: refined Slater duality for second-order cone programs.

The last two are special cases of the idea behind Theorem `thm:slater`, and the paper mentions neither.

Theorem 18.6 (Straszewicz) is not only in ReasBook. TauCeti has it for compact convex sets in Hilbert spaces (`TauCeti.extremePoints_subset_closure_exposedPoints`), and PaperLib for compact convex sets in finite dimension (`Convex.extremePoints_subset_closure_exposedPoints`).

**Replacement:** "ReasBook has, on $\R^n$, most of the theorems of~\cite{R} behind Section~\ref{sec:polyhedral} with their corollaries. Only there did we find the sum rule, the conjugate formula and Fenchel duality for one polyhedral and one general convex function. PaperLib has the conjugate of $h \circ K$ for polyhedral $h$ and duality under a refined Slater condition for conic and second-order cone programs. Missing here are Theorem~18.6, which all three projects have at least for compact sets, and Theorems~20.4 and~20.5, which ReasBook has."

### 5. The local formula for polyhedral functions is not Theorem 23.10 (medium)

**Place:** Section 2.6, "Polyhedral functions and linear programs": "The formula is~\cite[Theorem~23.10]{R}".

**Evidence:** Rockafellar's theorem says that $\partial f(x)$ and $f'(x;\cdot)$ are polyhedral and that $f'(x;\cdot)$ is the support function of $\partial f(x)$. It does not state $P(x+y) = P(x) + \sigma(y)$ on a neighbourhood. The Lean docstring correctly says "sharper than".

**Replacement:** "This is sharper than~\cite[Theorem~23.10]{R}, which has the support function as the directional derivative"

### 6. The number of books is wrong (medium)

**Place:** "They come from parts of seven books (…)" in "Differences from the books", and "parts of seven books and a few papers" at the start of "What the formalization shows about the literature".

**Evidence:** The first sentence covers all entries, including those with weaker hypotheses. `FINDINGS.md` has five entries on Rockafellar and one on Rockafellar–Wets (Proposition 10.5). Neither book is in the list.

**Replacement:** "nine books", with "Rockafellar, Rockafellar and Wets" added to the list. Alternatively, restrict the sentence to the errors.

### 7. Theorem 9.1 is only partly covered (minor)

**Place:** after Theorem `thm:closed`: "(i) is~\cite[Theorems~9.1 and~20.3]{R}".

**Evidence:** Theorem 9.1 also describes the closure and the recession cone of the image. Part (i) gives only closedness.

**Replacement:** "(i) gives the closedness statements of~\cite[Theorems~9.1 and~20.3]{R}"

In "Weaker hypotheses", the list "Theorems 9.1, 20.3 and 27.3" omits Theorem 9.2, which the `FINDINGS.md` entry names.

### 8. The example $\max(-x, 0)$ is not explained (minor)

**Place:** end of "Closedness and existence of minimizers".

**Evidence:** The reader cannot see what the example shows. The function is constant on $[0,\infty)$, but its extension to $\R$ grows in the direction $-1$, so the condition of part (ii) fails for the extension.

**Replacement:** "This covers $\max(-x, 0)$ on $[0, \infty)$, where (ii), applied to the function on $\R$, does not: its recession function is positive at $-1$." Or delete the example.

### 9. Unclear wording in Section 2.6 (minor)

- **Theorem `thm:polycalc`:** $f$ may take the value $-\infty$, so the sum depends on a convention. Add after the theorem: "Sums use $-\infty + (+\infty) = -\infty$ (Section~\ref{sec:ereal})."
- **Finitely many functions:** "where a common point in the domain suffices for the polyhedral ones" can be misread. Write: "if one point lies in the domain of every polyhedral function and in the relative interior of the domain of every other one".
- **"$\operatorname{rec} f$ is the recession function":** define it, for example "$\operatorname{rec} f(d) = \sup_{x \in \dom f} (f(x + d) - f(x))$".

### 10. Cuts, so that the paper does not grow

- **Weaker hypotheses:** this paragraph repeats Section 2.6. With findings 1–3 applied, delete "The semicontinuity can be dropped by reading … in this case;" and leave that remark to `FINDINGS.md`. Also delete "The criteria of Theorem~\ref{thm:closed} put … reduce to the printed theorems."
- **PaperLib paragraph in "Related work":** shorten the list of what was *not* found there to one sentence. It ages quickly, and finding 4 shows the risk of such claims.
- **"Extreme points":** cut "without the closure of the Krein–Milman theorem". "What had to be built" says it again.

## Checked and found correct

**Mathematics and Lean**
- I compared the theorems and named claims of Section 2.6 with their Lean statements, including all four cases of `thm:polycalc`, `thm:lpvalue`, `thm:closed` and `thm:minkowski`. Apart from the wording points above, they agree, with all hypotheses.
- The two-step proof described for the refined Slater theorem matches the description in the module.
- The changed passages on LP duality and vertex solutions agree with the library.
- All Lean names in the paper exist at `9d0e6e8`. The one unmatched string, `_of_linear`, is a suffix.

**Citations**
- Rockafellar's Corollary 6.5.2 and Theorems 9.2, 18.5, 19.1, 20.3 and 27.3, and Fact 15.25 of Bauschke–Combettes, are cited correctly.
- The bibliography entries for Goldman–Tucker and Luan–Yao–Yen match Crossref.

**Other projects**
- Minkowski–Weyl is in TauCeti, Mei, ReasBook and (rational polyhedra) PaperLib, as stated. TauCeti's file names Mei as its source.
- Mathlib at the pinned version has only the direction the paper says.
- PaperLib has strict complementarity over ordered fields, face-lattice results and closed images under the stated condition.
- ReasBook has Theorems 18.6, 20.4 and 20.5.
- The oka paragraph keeps the authorship, the licence and the statement about adapted code. The shortened PaperLib and optlib passages lost no necessary credit that I noticed.

**Statistics:** the sums of Table 1, the counts of files, commits, examples, findings and reviews, and the Beck percentages are consistent with each other and with `ROADMAP.md`.

**Wording:** the overlap script, run on this version of the paper with a threshold of 8 words, gave five hits. All are common technical phrases, none in Section 2.6. My reading found no close paraphrase of Rockafellar there.

## Not checked

- No Lean build. I compared statements by reading only.
- The values of the `\ci…` macros and the Rockafellar coverage (`\rc…`), as instructed.
- The other projects were searched by text and read in part, at one commit each, so "not found" is not proof of absence.
- The theorem numbers of the two papers by Luan and coauthors come from the first arXiv versions. Check them against the journal versions before citing.
- Older sections that did not change since v1.7 were read, but not compared again with their sources.
- The layout of the PDF.
