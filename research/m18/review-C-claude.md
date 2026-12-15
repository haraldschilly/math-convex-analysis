# Review of M18-C (commit 438c400): `LipschitzOptimization.lean`

Reviewer: Claude (independent). Sources read: `AGENTS.md`, `DESIGN.md`, M18 section of `ROADMAP.md`, the
package brief, the full file, the diffs of `verify/NonVacuity.lean`, `BranchAndBound.lean`, `FINDINGS.md`,
`README.md`, `ROADMAP.md`; HT 3rd ed. Chapter XI pp. 603–621 (text extracted and the pages with formulas lost by
the OCR, pp. 605, 613–618, read as rendered images); Sukharev, *Minimax Models in the Theory of Numerical Methods*
(Kluwer 1992), Chapter 1 Section 4.14 and Chapter 4 Sections 4.1–4.2. No Lean was run (not needed).

**No wrong Lean statement found.** Every statement I checked is true and the hypotheses are satisfiable. The
findings are about attribution, how faithful some statements are to HT, and wording in FINDINGS/ROADMAP.

---

## 1. Proposition XI.1: verdict

**HT's text (pp. 614–615, checked on the page images).** Let f(x¹),…,f(x^{k−1}) be the values of f ∈ Φ_L[a,b] at
the first k−1 evaluation points of "a saw-tooth cover algorithm"; Φ_{k−1}(f) is the set of L-Lipschitz functions
that agree with f at these points; φ* = min φ[a,b];
(17) Δ_k(φ) := min{φ(x¹),…,φ(xᵏ)} − φ*; (18) Δ_k := sup{Δ_k(φ) : φ ∈ Φ_{k−1}(f)}; xᵏ should minimize Δ_k.
"Proposition XI.1. Piyavskii's algorithm is optimal in one step in the sense of (17), (18)." The statement
has no restriction on k. Algorithm XI.3 (p. 613) starts at x¹ = (a+b)/2, and HT state just below it: "the second
and the third evaluation points in Piyavskii's algorithm are a and b, where x² = a implies x³ = b". So the third
point is a step of HT's own algorithm, and HT say what it is.

**Arithmetic (checked by hand).** f t = |t − 1/2|, [0,1], L = 1, x¹ = 1/2 (f = 0), x² = 0 (f = 1/2).
F₁ = −|t − 1/2| is minimal at 0 and 1, so x² = 0 is a legitimate choice. F₂ = max(−|t−1/2|, 1/2 − |t|) = 1/2 − t on
[0,1] (for t ≥ 1/2 the two cones coincide), so its unique minimizer is 1 = b. Every φ ∈ Φ₂ equals 1/2 − t on
[0,1/2], and the record value is 0.
- At y = 1: with v = φ(1), min φ on [1/2,1] ≥ v/2 − 1/4, so Δ(φ) ≤ min(0,v) − (v/2 − 1/4) ≤ 1/4. φ = max(1/2 − t, t − 1)
  attains 1/4 (t = 3/4). So Δ(1) = 1/4.
- At y ∈ [1/2,1], d = y − 1/2, w = φ(y): Δ(φ) ≤ max(d/2, 1 − y) = max(d/2, 1/2 − d) in both cases w ≥ 0 and w < 0. For
  y = 7/8 this gives 3/16. The best choice is d = 1/3, **y = 5/6, Δ = 1/6**.

So Δ(1) = 1/4 > 3/16 ≥ Δ(7/8), and Piyavskii's third point is not one-step optimal.

**Is this a misreading?** I checked the readings that might rescue HT:
- Start with both endpoints evaluated: no. HT's Algorithm XI.3 starts at the midpoint, and p. 613 says the 2nd and
  3rd points are a and b.
- Another error notion: no. (17) is exactly the record value minus the true minimum, and (18) is the sup over Φ_{k−1}(f).
- The statement is meant only once a and b are evaluated: this is the one charitable reading that works. The
  paragraph before (p. 614) says "suppose that for k ≥ 3 the first k evaluation points … a = y¹ ≤ … ≤ yᵏ = b".
  HT's proof uses the neighbours a_{k−1} < x^{p,k} < b_{k−1}, which exist only in that setting. The
  proposition does not repeat this assumption. Its set-up even speaks of the points of "a saw-tooth cover
  algorithm" in general, which need not contain a or b.
- **Literature (new, from this review):** Sukharev 1992, Chapter 4, Section 4.2, p. 173, derives the one-step optimal
  algorithm for exactly this class (maximization of M-Lipschitz functions on [0,1], record-value error). It takes
  Piyavskii's point only when the extremal point of the cover is not 0 or 1. At an endpoint it takes β₁/3, or
  1 − (1 − α_{i+1})/3, i.e. one third of the way from the endpoint to where the record level is reached. Sukharev
  then says that only "starting from the third step" it coincides with the polygonal (Piyavskii–Shubert) method.
  In the example this rule gives 1 − (1 − 1/2)/3 = **5/6**, the optimum computed above. So the finding is
  confirmed independently, and it is essentially contained in Sukharev's analysis. HT cite Sukharev (1985) for
  the definition (p. 614).

**Verdict.** The counterexample is correct and faithful. It refutes Proposition XI.1 as printed, which is stated
for "Piyavskii's algorithm" without restriction, at a step HT themselves describe. It does not rest on a
misreading. In fairness, the proposition is true under the standing assumption of the preceding paragraph (a and
b already evaluated), and that is what the proof uses. FINDINGS should present it that way: "false as stated at
the third point (the endpoint step); true from the fourth point on, the setting of the paragraph before it. The
one-step optimal choice at an endpoint is known from Sukharev." It can stay in "Statements that are false as
stated".

**The Lean counterexample** `not_oneStepOptimal_third_point` (LipschitzOptimization.lean:1101) formalizes it
faithfully:
- x² = 0 minimizes F₁;
- 1 is the unique minimizer of F₂;
- there is φ ∈ Φ₂ and t with err(φ, 1, t) ≥ err(ψ, 7/8, s) + 1/16 for all ψ ∈ Φ₂ and s ∈ [0,1].

This gives Δ(1) ≥ Δ(7/8) + 1/16, a strict violation. The index shift (Lean `sawtooth … k` = HT F_{k+1}) is handled
correctly.

**The corrected statement** `exists_error_le_of_isMinOn` (:1053) is the right sup-free form of Δ(p) ≤ Δ(y). The pair
(φ, t) and the expression min(incumbent, φ p) − φ t, with sup over t ∈ [a,b], give exactly (17) with φ* attained.
The class `lipschitzInterpolants f L a b x k` is Φ_{k−1}(f).

The **unrestricted y : ℝ is fine**. It is a harmless strengthening. For y ∉ [a,b], Φ does not constrain ψ(y), so the
error at such a y is the maximal one, f̂ − min F. The construction ψ = max(F, max(F y, f̂) − L|· − y|) handles it.
HT's comparison (xᵏ ∈ [a,b]) is the special case. `IsPiyavskiiRun.exists_error_le` (:1079), stated once a and b are
evaluated, is the right "from the fourth point on" form.

### Findings on item 1

1. **should fix**, FINDINGS.md:142–152, ROADMAP.md (M18-C item, "Proposition XI.1 … **is false as stated**"),
   LipschitzOptimization.lean:115–129 and :1092–1100.
   - Add the context: the paragraph before the proposition (p. 614) assumes a and b are among the points for k ≥ 3,
     and the proof needs this. The statement does not say so, and step 3 is the endpoint step HT describe on p. 613.
   - Replace "The literature was not searched for this entry" with the Sukharev reference: Sukharev 1992, Ch. 4,
     §4.2, p. 173, the one-step optimal rule with the one-third point at an endpoint, coinciding with Piyavskii's
     method only from the third step on.
   - Add `Sukharev1992` to `docs/references.bib`: A. G. Sukharev, *Minimax Models in the Theory of Numerical
     Methods*, Theory and Decision Library B 21, Kluwer, 1992. Check the DOI at Crossref; I believe it is
     10.1007/978-94-011-2759-2.
2. **minor**, :1092–1113. Consider using y = 5/6 (Δ = 1/6, Sukharev's one-step optimal point) in place of 7/8. The
   inequality then becomes err(ψ, 5/6, s) + 1/12 ≤ err(φ, 1, t). This ties the formal counterexample to the
   literature. Also consider adding `LipschitzWith 1 (fun t ↦ |t - 1/2|)` as a conjunct, so that the theorem shows
   f ∈ Φ_L as HT assume.
3. **minor**, :1049–1050. The docstring says "at any other `y ∈ [a, b]`", but the statement has `y : ℝ`. Say "at any
   `y` (in `[a, b]` or not)", as the implementation note does.
4. **minor (redundant hypothesis)**, :1053 and :1079. `hf : LipschitzOnWith L f (Icc a b)` follows in substance from
   `hφ`. `sawtooth_congr` with `hφ.2` gives `sawtooth f L x k = sawtooth φ L x k`. Then `sawtooth_apply_eq` and
   `sawtooth_eq_max` can be applied to φ, which is L-Lipschitz. Only the values of f at the points matter. Dropping
   `hf` makes the statement cleaner; otherwise say in the docstring that it is not essential.

## 2. Faithfulness of the other statements

Checked against the text:
- the cover (7);
- the Lipschitz bounds (6);
- (8), (9) (`toothPoint`, `toothValue`);
- (15), (16) (`exists_eq_toothPoint_of_isMinOn`);
- (22);
- (33), with HT's L' = Lean L and HT's L = Lean K (`toothPoint_sub_le`);
- Algorithm XI.3 (p. 613: x^{k+1} ∈ argmin F_k([a,b]), F_ε = min F_{k+1} is updated; the OCR loses this line, the
  image shows it). `IsPiyavskiiRun` is a faithful generalization (any start, no stop, arbitrary ties).

The Lean indices are shifted (Lean k = HT k+1); this is documented. The test at Lean `k` is HT's test at step k+1, so
"k ≤ ⌊L(b−a)/ε⌋₊, i.e. at most ⌊…⌋₊ + 1 evaluations" is counted correctly.

5. **should fix (wrong attribution)**, :685–686 (`isMinOn_of_mapClusterPt`), :111–112 (implementation note), and
   Main statements :66–70. Proposition XI.2 (p. 618, checked on a 300 dpi render) says "every accumulation point of
   {xᵏ} is an optimal solution". There xᵏ is the **current iteration point (24)**, the incumbent *point* with
   f(xᵏ) = α_k. It is not the evaluation points zᵏ. The docstring's "there for the points `z k` of the branch and
   bound form, which are the points `x (k + 1)`" and the note "speaks of the accumulation points of the
   evaluation points" are therefore wrong.
   - For incumbent points, HT's statement is immediate from `tendsto_incumbent` and continuity.
   - The Lean statement about all evaluation points is a different and stronger statement. It is the one HT's proof
     works with, via zᵏ in (28)–(32).
   - Fix: reword ("HT state it for the incumbent points (24), for which it follows from `tendsto_incumbent`; here
     for all evaluation points"). Optionally add a two-line corollary for a sequence of incumbent points.
6. **should fix (Theorem XI.1 model)**, :1173–1183 (`ZeroOrder.exists_lipschitzWith_lt_output`), FINDINGS.md:382–383.
   HT's theorem excludes every algorithm "that uses only a finite number of function evaluations". The number may
   depend on the data, as with any stopping rule. The Lean statement quantifies over a **fixed** budget N, and the
   FINDINGS entry even paraphrases HT as "no method with a fixed number of evaluations", which misstates HT.
   - The model is easy to make faithful. `exists_lipschitzWith_output_eq_zero` (GlobalComplexity.lean:613), with ε
     small enough that N + 1 < (⌊L/(2ε)⌋₊ + 1)ⁿ, gives f with `M.history f N = M.history 0 N`, f = 0 at the answer
     and f y = −ε on the box. This holds for every N, including N = 0.
   - So state `∃ f, LipschitzWith L f ∧ M.history f N = M.history 0 N ∧ ∃ y ∈ Icc 0 1, f y < f (M.output f N)`.
     Add a sentence: for a method with a stopping rule (the stopping time a function of the history), take N = its
     stopping time on the zero function; on f it stops at the same time with a non-optimal answer.
   - This is also a shorter proof than the contradiction via `pow_le_of_forall_output_lt_add_of_two_mul_le`, and it
     removes the near-duplication with GlobalComplexity.
   - Consider moving the theorem to `GlobalComplexity.lean`. It is n-dimensional and uses only that file.
7. **should fix (not a finding against HT)**, FINDINGS.md:382–389 ("and the theorem needs `L > 0`"), ROADMAP item,
   :130–133. HT's definition (1), p. 604, requires "a constant L = L(f,M) > 0". So L > 0 is part of HT's setting,
   not a missing hypothesis. Keep the remark in the module docstring with "(as in HT's definition (1))" and
   remove it from FINDINGS.
8. **should fix (overstatement)**, :90–91, :578–579, FINDINGS.md:386–387, ROADMAP item ("HT do not prove that the
   algorithm stops").
   - Proposition XI.2 gives lim β_k = min f = lim α_k, so α_k − β_k → 0. Termination of Algorithm XI.3 for ε > 0 is
     an immediate corollary, under HT's Lipschitz assumption.
   - What HT do not give is an **explicit bound** on the number of iterations. They refer to Danilin (1971) and
     Hansen et al. (1989, 1991) for such studies (p. 612). To my knowledge, Hansen–Jaumard–Lu, Math. Oper. Res.
     1991, bound Piyavskii's iteration count relative to the reference cover; verify this before citing it.
   - Reword: "HT give no bound on the number of iterations; termination itself follows from Proposition XI.2. Here
     the elementary bound ⌊L(b−a)/ε⌋₊, valid for every f." The "for every f" (no Lipschitz assumption) is a genuine
     plus worth keeping.
9. **minor (wording)**, FINDINGS.md:383–385, ROADMAP, :134–137. On the proof of Theorem XI.1 (p. 605, checked on the
   image):
   - The condition is printed as f(x*) > f(xʲ) − L(xʲ − x*). With xʲ < x*, this can never hold, since by the
     Lipschitz condition f(x*) ≤ f(xʲ) + L(x* − xʲ). So the printed proof is vacuous.
   - The intended condition f(x*) > f(xʲ) − L(x* − xʲ) fails exactly when f falls with slope L from xʲ to x*.
   - HT use only the left neighbour (the right one only if there is no left one). So the proof breaks as soon as
     the left chord has slope −L. "Slope L on both sides" is the condition under which switching sides would not
     help either; state it precisely.
   - The fix "choose a suitable f, e.g. a constant" is correct.
10. **"not in HT" claims.**
    - The finite termination bound: correct that HT give no bound (but see 8).
    - "Every minimizer is a cluster point for L > K": correct that HT do not state it. Their remark after
      Proposition XI.2 uses L' > L only to get exhaustiveness via (33), (34). This is likely known. HT mention that
      Basso (1982) treats convergence and the approximation of the whole set X* (p. 611), and Strongin–Sergeyev
      have results of the form "L' > L ⇒ every global minimizer is a limit point" for related methods. I did not
      verify either. The docstring wording "not stated there" is accurate and claims no novelty; keep it so.
    - "False for L = K" (`exists_isPiyavskiiRun_not_mapClusterPt`, :838): true for the predicate. The run stalls at
      an evaluated optimal point after the gap has closed, where HT's algorithm (UL, ε = 0) stops. The docstring
      says so. README's "(false for equal constants)" should add "for runs continued after the gap closes"
      (**minor**).

## 3. Hypotheses and non-vacuity

- I found no vacuous or contradictory hypotheses. `IsPiyavskiiRun` is inhabited for every f, L and start
  (`exists_isPiyavskiiRun`), and concretely by `lp_run`.
- Redundant hypotheses: `hf` in item 4. `hL : 0 ≤ L` in `exists_incumbent_sub_bound_le` (:580) is also superfluous:
  for L < 0, `incumbent_sub_sawtooth_le` gives a gap ≤ 0 < ε at k = 0, and ⌊…⌋₊ = 0. This is a nit; keep it if
  you prefer.
- NonVacuity exercises every main theorem on concrete data or an existing run:
  - `lp_run` (1/2, 0, 1, 1/3, 1/3, …) hits the minimizer at step 3 and then stalls. The convergence examples are
    therefore eventually constant. That is legitimate but weak.
  - The `L = 2` example uses an abstract run from `exists_isPiyavskiiRun`, which is the meaningful one for
    `mapClusterPt_of_isMinOn`.
  - The corrected Proposition XI.1 is applied at k = 2 with a, b evaluated, and both counterexamples are concrete.
  - Optional (**minor**): an `L = 2` run on `lpF` with the first few points computed, so that the convergence
    theorems are shown on a run that does not stop on an optimum.

## 4. Definitions and API for later packages

- The decision not to instantiate `BranchAndBound.IsRun` is sound and well argued in the implementation notes
  (:97–110). M18-D/E/F (McCormick and spatial B&B, αBB, interval B&B) all live on boxes in `ι → ℝ` and will use
  `BranchAndBound.IsRun` directly; nothing in this file is needed there. The file correctly reuses
  `BranchAndBound.incumbent` and its lemmas.
- I found no duplication of library or Mathlib lemmas, apart from Theorem XI.1 versus GlobalComplexity's resisting
  oracles (item 6). `grep` finds no other saw-tooth or Piyavskii code.
- **minor**: `ConvexAnalysis.LipschitzOnWith.comp_neg_Icc` (:731) sits in a namespace where dot notation
  `hf.comp_neg_Icc` does not resolve, because `hf : _root_.LipschitzOnWith`. Rename it to
  `lipschitzOnWith_comp_neg_Icc`, or derive it from Mathlib's `LipschitzOnWith.comp` with the isometry `neg`
  (Lipschitz constant 1) and a `MapsTo`.
- **minor**: types are mixed: `L : ℝ` in `sawtooth`/`IsPiyavskiiRun`, `L : ℝ≥0` in `lipschitzInterpolants` and the
  one-step results. NonVacuity needs a `simpa` cast. This is acceptable; a short note in the implementation notes
  would help users.

## 5. Documentation

- The module docstring follows the required structure (title, summary, Main definitions, Main statements,
  Implementation notes, References, Tags).
- The citations are correct: §XI.1.1 for (4), (6)–(9); §XI.1.2 for Algorithm XI.3, (15)–(18), Prop. XI.1; §XI.2.1
  for (22), Prop. XI.2, (33); p. 605 and pp. 615–616.
- The exceptions are items 1, 5–9.
- Add `Sukharev1992` to the References section and to the bib (item 1).

## 6. Proof simplifications (lower priority)

- Theorem XI.1: direct from `exists_lipschitzWith_output_eq_zero` (item 6), which is shorter and stronger.
- `LipschitzOnWith.comp_neg_Icc`: via `LipschitzOnWith.comp` (item in §4).
- `exists_incumbent_sub_bound_le`: the two symmetric branches of `hinj` (:597–607) can be merged with
  `wlog`/`lt_or_gt_of_ne` plus `abs_sub_comm`.
- `exists_error_le_of_isMinOn`: with `hf` dropped (item 4), `hFx` comes from φ via `sawtooth_congr`. This is
  no longer, and removes one hypothesis.

## Summary

| # | where | severity |
|---|---|---|
| 1 | Prop XI.1 entry: add context (p. 614 standing assumption) and Sukharev 1992 §4.2 p. 173; bib entry | should fix |
| 5 | Prop XI.2 cluster points: HT's {xᵏ} are the incumbent points (24), not the evaluation points | should fix |
| 6 | Theorem XI.1: fixed N ≠ HT's "finite number"; add history equality; FINDINGS paraphrase wrong | should fix |
| 7 | "theorem needs L > 0" is HT's definition (1), not a finding | should fix |
| 8 | "HT do not show it stops": termination follows from Prop XI.2; only a bound is missing | should fix |
| 2, 3, 4, 9, 10 | 5/6 point, y-docstring, redundant `hf`, proof-slip wording, README wording | minor |

**Verdict on Proposition XI.1:** the counterexample is arithmetically correct, faithful to (17), (18) and to HT's
own Algorithm XI.3, and confirmed independently by Sukharev's one-step optimal rule. It refutes the statement as
printed. The statement is true under the assumption of the paragraph before it (a and b already evaluated, i.e. from
the fourth point on), which the Lean corrected statement proves. The finding should be kept, with that context and
the Sukharev reference added.
