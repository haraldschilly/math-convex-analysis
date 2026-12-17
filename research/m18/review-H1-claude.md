# Review of M18-H1 (commit d40f23d), independent Claude agent

No Lean statement is false or vacuous. Every main theorem is applied to Example VII.2 in NonVacuity: the run with
`falkSolandRule`, the Kalantari–Rosen run, and `isNormal_lipschitzBound`. The hypotheses of
`isConsistentRun_of_isNormal` hold for both intended rectangular rules (`hx` with `x k = pt (sel k)`, `hmono` from
`falkSolandBound_le_cons`) and should also hold for the H2 LP bounds, which increase along the tree. All book claims
were checked against page images (printed pp. 298, 344, 366–380). Lean was not run; the findings come from reading
the code and the pages.

## Book claims confirmed
- p. 371: rule (i) is called "bisection" and rule (ii) "ω-subdivision", so the names are swapped. p. 374 is correct
  (rule (i) is Falk–Soland). p. 379 introduces the ω-run with "Applying rule (ii)".
- p. 374 cites "Corollary VII.8"; VII.8 is a different corollary in Section VII.3; VII.9 is meant.
- "Step 5": Algorithm VII.6 subdivides in Step 4 and updates the incumbent in Step 5. Step 5's own text, Corollary
  VII.9 and p. 374 all say "subdivision in Step 5".
- p. 374 prints "½(s_j − r_j)²" as the maximum of the product; it should be (s_j − r_j)²/4. (46) is still right:
  λ/2 · ¼ = λ/8.
- Example VII.2, ω-run: Fig. a on p. 380 shows M₁ cut vertically at x₁ = 7 through ω¹, and the text says j₁ = 1. The
  gaps at (7,3) are ½·2·7·1 = 7 and ½·8·3·1 = 12, so rule (i) (argmax |gap|) forces j = 2. The (49) estimates tie at
  16 = 16. Later iterations (j = 2, 2) agree with both rules. Confirmed.
- The lim inf (underlined lim) in Definitions VII.1, VII.4 and VII.7: confirmed.
- Proof of Proposition VII.17 (i), p. 370 (c₁, d₁ are the root edge from (SCP) on p. 366; the proof never defines
  them).
  - Gap 1 is right. After the second subsequence (ω₁ʰ → ω̄₁), ω₁ʰ⁻¹ is no longer an endpoint of [r₁ʰ, s₁ʰ]. The
    endpoint case ("r₁ʰ = c₁, s₁ʰ = ω₁ʰ⁻¹ ∀h") uses the same false step. Even across consecutive 1-cuts,
    |ω₁ʰ − ω₁ʰ⁻¹| need not tend to 0, because the cut points can alternate between the two ends of a nondegenerate
    limit edge. So the proof needs a new idea, which the Lean proof supplies.
  - Gap 2 is right but minor: the Lipschitz bound on |f₁(s₁ʰ) − f₁(r₁ʰ)| needs r₁ʰ, s₁ʰ inside a compact
    subinterval of (c₁, d₁), which fails when r₁ʰ = c₁. Easy to repair: when the limit edge is nondegenerate, the
    secant slopes are bounded anyway. FINDINGS should not present it as on a par with gap 1.

## Findings
1. One-sided normality vs HT's absolute value; FINDINGS and docs overclaim (book claim / documentation).
   `IsNormal`, `isNormal_falkSoland`, `IsFalkSolandRule`, FINDINGS, README. HT's (26) and (38) are
   `lim inf |f(ωʰ) − β(M_h)| = 0`, and rule (i) is `argmax_j |f_j(ω_j) − φ_j(ω_j)|`. `IsNormal` and
   `IsFalkSolandRule.gap_le` use the signed gap. They agree when β is a lower bound at feasible points, and for rule
   (i) when the summands are concave. Counterexample without concavity: f₁ = t², f₂ = 0 on [−1,1]×[0,1], D the box;
   the relaxation is constant, pt = (0,0), gaps −1 and 0, so the rule cuts along j = 2 at the endpoint 0 and the upper
   child is the same box; the library's `IsNormal` holds, HT's (38) fails. So "normality needs only continuity, no
   concavity" is true only for the one-sided notion. Fix: say so in the `IsNormal` docstring and qualify FINDINGS,
   README and the module docstring, or drop the claim. Also `isNormal_falkSoland_of_isMidpointRule` needs no
   continuity at all, only (40).
2. `Box.bisectionRule` docstring says longest-edge bisection "is the rule (ii) with σ_j = s_j − r_j"; these σ need
   not satisfy (40) (√t: the gap at s/4 is √s/4). Reword.
3. `falkSolandRelax_eq_convexEnvelope` assumes nondegenerate boxes; the identity holds for `B.1 ≤ B.2`. Generalize or
   reword; a corollary `falkSolandRelax_quadratic = convexEnvelope` would justify citing Proposition VII.18 (1).
4. `IsNormal` docstring states unproved that HT's Definition VII.1 (cones, `lim inf ‖qˢ − ωˢ‖ = 0`) implies it. Mark
   as an H2 item or cite the result.
5. Rule hypotheses (`IsFalkSolandRule.snd_eq`, `gap_le`, `IsMidpointRule.le_fst`, `snd_eq`) quantify over all boxes;
   only feasible ones are used. Restrict. HT require cuts in the open interval; the library allows endpoint cuts:
   say so.
6. `cutTree` rules depend only on the box; hybrid processes would need node-dependent rules. Note the restriction.
7. "Neither rule is exhaustive": rule (ii) with Kalantari–Rosen estimates and all c_j > 0 is exhaustive. Write "in
   general".
8. Theorem VII.11 statement: fine; deviations are recorded.
9. ROADMAP / module docstring: add that c₁, d₁ are undefined in the p. 370 proof and that the endpoint case has the
   same consecutive-cut problem.
10. Simplifications (low): `ConcaveOn.secant_le` via `ConvexOn.secant_mono` on `-g`; `concaveOn_quadratic` via
    `convexOn_pow`; `exists_modulus_of_continuousOn_Icc` for any compact set; a shared private lemma for the two
    normality proofs.

## Checked and correct
`IsNormal` (lim inf ≤ 0 via `∃ᶠ … < ε`); `IsConsistentOnPaths.isNormal`; `Box.cut`, `cutTree`,
`isSubdivision_cutSet`; the quadratic formulas against (45)–(48); `tendsto_kalantariRosen`; the hypotheses of
Theorem VII.11 against (SCP) and the generalization to closed D and any feasible minimizer; the pentagon vertices,
the bound −104, f(7,3) = −85, β₁₁ = β₁₂ = −97; references.bib; module docstring order.
