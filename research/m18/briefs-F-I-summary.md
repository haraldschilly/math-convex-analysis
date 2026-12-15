# Briefs M18-F to M18-I: summary of the research agent (2026-12-15)

Intermediate research notes; not checked by a second reader. Briefs: package-F.md … package-I.md. Every theorem number
was checked on the page (mostly page images). The GitHub search limit was hit during the survey: repeat the Mathlib
PR searches before implementing.

## Possible findings (to be verified when implemented)
- **Neumaier, Theorem 4.5.12** looks false as stated: A = ([2,3], 1; 1, 2), b = (1, 2), C = I gives β = 1/2 and a
  thin hull A^H b = (0, 1), but A^G b = ([−1/18, 1/20], [9/10, 10/9]) (exact rational arithmetic). The proof applies
  Theorem 4.4.9 to a matrix not of the form CA. Holds when mid(CA) is diagonal (incl. C = Ǎ⁻¹). Search the
  literature before FINDINGS.md. Theorem 4.4.12 leaves the H-matrix hypothesis implicit.
- **Horst–Tuy, Proposition VII.11** appears false (explicit counterexample in ℝ³); its corollaries survive with a
  lexicographic potential. Rule names (i)/(ii) swapped around Proposition VII.17 and Corollary VII.9; inequality slips
  in Algorithms VII.1*, VII.2 and on p. 320; a gap in Example VII.2.
- **Horst–Tuy, Proposition IX.4** appears false when f(x⁰) = −∞ (missing x⁰ ∈ dom f). Proposition IX.8: the α of the
  proof can exceed 1. Theorem IX.5: unused convexity hypothesis. Proposition IX.2's proof works only for bounded Y.
- **Horst–Tuy, Chapters V/VI**: Proposition V.9 claims c_ii > 0 for C only positive semidefinite; Proposition V.5
  (Jacobsen) has three gaps in the proof; Lemma VI.2 has an unjustified strict inequality; Proposition VI.6 is false
  when all μ(v) < 1; wrong cross-reference in Theorem V.3.
- Library: the docstring of `IntervalBranchAndBound.lean` cites Moore–Kearfott–Cloud Algorithm 11.1 for best-first
  selection; Algorithm 11.1 is breadth-first, best-first is Algorithm 6.1.

## F – interval branch and bound (F1) and Neumaier 4.3–4.5 (F2)
- Already done: `exists_isMinOn_and_tendsto_interval`, `..._meanValue`, `isLowerBound_and_isConsistent_of_mem_Icc`.
- F1 `IntervalGlobalOptimization.lean` (+ generic lemmas in `BranchAndBound.lean`): iteration bound for any bound on
  the bisection tree; rate O(k^(−α/n)) of the lower bounds for inclusion functions of order α (make
  `exists_lt_two_pow_le_length` public); inclusion functions of order α (natural extension order 1, mean value form
  order 2) with a bridge to `IsBoxRelaxation`; Moore–Skelboe: leading boxes converge to the minimizer set
  (counterexample: other boxes need not, even with the cut-off test); breadth-first list of MKC Algorithm 11.1
  (Ichida–Fujii / Hansen cut-off): no minimizer lost, Hausdorff distance → 0; optional monotonicity and interval
  Newton deletion tests. Ratschek–Rokne not available: from first principles, cite for ideas.
- F2 `IntervalGaussSeidel.lean`: Neumaier's Γ operator 4.3.1–4.3.15 (4.3.5, 4.3.9); fixed point inverse 4.4.4–4.4.13
  (Barth–Nuding 4.4.8, 4.4.9, Thiel 4.4.12); 4.5.10–4.5.13; 4.5.14/4.5.15 optional.

## G – Horst–Tuy Chapters V, VI: `ConcaveCuttingMethods.lean`, `ConcaveSuccessiveApproximation.lean`
- Section III.3 (Lemma III.2, Theorem III.2, Corollary III.2); Theorem V.1, Theorem V.2 as a cycle predicate; deep
  cuts (Theorem V.4 without the infimum, weaker hypotheses; Proposition V.6, Corollary V.1, Propositions V.7–V.9);
  Proposition VI.1, Corollary VI.1; Falk–Hoffman (Theorem VI.4); polyhedral annexation (Proposition VI.4, Theorem
  VI.3); concave interpolant (Proposition VI.10, Theorem VI.5, Proposition VI.14). Reuse `ConcavityCuts`,
  `ConcaveMinimization`, `OuterApproximation`, `BasicFeasible`.

## H – Horst–Tuy Chapter VII: `RectangularBranchAndBound.lean`, `ConicalBranchAndBound.lean`
- Run-independent normality predicate (Definitions VII.1, VII.4, VII.7) with `IsRun.isConsistentRun_of_isNormal`;
  Falk–Soland normal rectangular algorithm (Proposition VII.17 (i), Theorem VII.11, Corollary VII.9) with
  `convexEnvelope_pi_Icc_sum`; Proposition VII.18 as αBB with α = λ/2; exhaustiveness of simplex sequences
  (Proposition VII.4, Corollary VII.3, Proposition VII.6, Lemma VII.6); conical branch and bound (Theorem VII.3);
  exact simplicial subdivision.

## I – Horst–Tuy Chapters VIII, IX: `SpecialConcaveProblems.lean`, `Decomposition.lean`
- Minimum principle on standard-form polyhedra ([R, Corollaries 32.3.1, 32.3.4]); Proposition IX.1 for unbounded
  polyhedra (closes item D's gap); Propositions IX.2, IX.4; complementarity (Propositions IX.5, IX.6, IX.8
  Pardalos–Rosen); reverse convex constraint (Theorems IX.4, IX.5, Proposition IX.13); Chapter VIII: Propositions
  VIII.1–VIII.3, Benders cuts (VIII.4–VIII.6), Pardalos–Rosen bound (Lemma VIII.1, Theorem VIII.3) via
  `sub_alphaBB_le`, a generic branch-and-bound theorem in the nonlinear variables.
- Left out: network flows (graph theory; open Mathlib PR #43017), polyhedrality statements (Minkowski–Weyl, M20).

## Suggested ROADMAP changes
- F: reword to what is new; split F1 (branch and bound) and F2 (Neumaier 4.3/4.4/4.5.10–4.5.13; completes Neumaier
  Chapter 4, not needed for soundness of the interval Newton steps; keep in M18 or move to M30).
- H before G and I (cone API and normality); reword to "normal and exhaustive subdivisions (simplicial, conical,
  rectangular), Falk–Soland, conical branch and bound"; leave out Algorithms VII.1*, VII.2 (Theorems VII.4–VII.6)
  and END processes; split H1/H2 if long.
- G: narrow to Section III.3, Sections V.1, V.4 and Chapter VI without facet enumeration; move the cone partition of
  V.3 to H; leave out the facial-cut LP machinery.
- I after G and H; item D's note on unbounded polyhedra should point to I. Proposed order: F, H, G, I.
