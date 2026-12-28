# Review of paper v1.9

Reviewed by Claude: `paper/paper.tex` at commit `1dd67bd` (now `d5d3a04`), against the library at `82b4c3e`. **No printed theorem is false.** The theorems of
the section on Clarke's calculus for sets and maps and the changed passages agree with the Lean statements as read; nothing was
compiled. The main problems are one missing credit (1), one wrong "we did not find" (2) and one unfair comparison with Clarke (3).

## Findings

1. **Missing credit for equilibrium networks at kinks (important).** Bolte, Le, Pauwels and Silveti-Falls, *Nonsmooth implicit
   differentiation for machine-learning and optimization* (NeurIPS 2021, arXiv:2106.04350v2), is not cited in the section on networks, in the
   entry on Winston and Kolter (paper and `FINDINGS.md`), nor in `ConservativeJacobian.lean`. Its Proposition 3 gives the same formula for
   `z = σ(W z + b)` as a conservative Jacobian; it says that Winston and Kolter use the Clarke Jacobian "formally as a classical
   Jacobian". Its Theorem 1 is the unattributed statement that Clarke's Jacobian lies in the convex hull of every conservative Jacobian. The library
   adds that `R` need only be firmly nonexpansive, not path differentiable, and `W` and `c` only strictly differentiable at the point.
2. **Wrong "we did not find" about PaperLib (important).** At `a83cc06` it has elements of Clarke's gradient of the value function in
   optimal control (`Control/MayerValueFunction.lean`), subgradients of value functions of nonconvex parametric problems
   (`VariationalAnalysis/ParametricMinimization.lean`) and a Lipschitz implicit function theorem for strongly monotone maps
   (`NonlinearProgramming/GeneralizedIFT.lean`). Text searches still support two claims: no multiplier rule at a point with equations that are only
   Lipschitz, and no normal multipliers of calm problems. `PerturbedValue.lean` and `LipschitzInverse.lean` need the same correction.
3. **Misleading comparison with Clarke's proof (important).** Clarke (pp. 229–230) also applies Ekeland's principle. His maximum over unit
   multipliers is the Euclidean norm of the violations where it is positive, so the function is the same; only the way to differentiate it
   differs (Theorem 2.8.2 there).
4. **Attribution after the theorem on perturbed constraints (medium).** Part (iv) is part of Corollary 1 to Theorem 6.5.2, not the theorem. Clarke
   assumes a closed `C` throughout Chapter 6, so Proposition 6.4.3 is an exception for finite dimension only; the same slip is in `FINDINGS.md`.
5. **Incomplete credit in related work (medium).** TauCeti (4deea3d) has Clarke's gradient with the formula that avoids a null set
   (`clarkeSubdiff_eq_convexHull_limits`); PaperLib and OptimizationDynamics have the generalized gradient. All three have the theorem of Lyusternik and
   Graves, not only TauCeti.
6. **A caveat lost by shortening (minor to medium).** Nesterov, Theorem 4.2.4: whether the bound (4.2.65) on the number of stages holds is open.
7. **Unclear after shortening (minor).** Nesterov, Theorem 3.2.11: `Q` and `R` are fixed and `f` is 1-Lipschitz on the ball.
8. **Mathlib's share understated (minor).** The linear estimate in the theorem of Lyusternik and Graves comes from
   `ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse`.
9. **Lost precision (minor).** The union of the listed boxes converges, not the boxes; the citation of Moore, Kearfott and Cloud, Section 11.2.1, was lost.
10. **Typesetting (minor).** Two blank lines split sentences.
11. **Cuts (optional).** "Nothing is claimed as new" stands three times; `K` is introduced twice in the theorem on perturbed constraints; one entry of
    the bibliography is not cited.

## Checked and found right

- All names of the new section, the additions on networks, Lyusternik's theorem and the exact `ℓ₁` penalty match the text, with completeness near
  `x`, `k ≥ K`, finite dimension and Banach assumptions. All 598 names in `\lean` commands exist.
- The table by topic adds up; the counts of findings agree with `FINDINGS.md`; the counts for the three books are consistent.
- Burke 1991, Ioffe 2016, Nazarov 2025 and Fabian–Preiss 1987 were confirmed; so were the citations [RW, 6.28 and 6.38 (a)].
- The findings on Clarke's book (the open question on null sets, the misprint in 2.6.6, the steps in 2.5.8 and 6.4.3) are described correctly.
- The descriptions of PaperLib's intersection rule, Jacobian calculus and inverse function theorem, and of OptimizationDynamics' KKT results, hold.
- Runs of 8 words shared with Clarke, Rockafellar–Wets and others are common technical phrases.

## Not checked

Compilation, CI numbers, statistics against git; older theorems outside the changed passages; the single marks of the count of Clarke's book; the end of
Clarke's proof of 7.1.1; the claims about ReasBook, optlib, oka and Mei at the projects; bibliography entries other than those named.
