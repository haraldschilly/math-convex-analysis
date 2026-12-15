# Review of M18-A (commit cfe27ca): rates of convergence

Reviewer: Claude (independent review subagent). Read only; no Lean run.
Read: `ConvexAnalysis/ConvergenceRates.lean`, `ConvexAnalysis/ConvergenceRateBridges.lean`, the
M18-A item in `ROADMAP.md`, the two README rows, the `ConvergenceRates` section of
`verify/NonVacuity.lean`, `AGENTS.md`, `DESIGN.md` §5 and §7, the brief `package-A.md`, and the
source theorems of every bridge (NewtonLineSearch, NonlinearEquations, Kantorovich, Broyden,
QuasiNewton(Superlinear), SQP, DampedNewton, ConjugateGradient, IntervalNewton, LineSearchRates).
Checked against the text: Ortega–Rheinboldt Chapter 9 (9.1.1–9.1.8, E 9.1-2, 9.2.1–9.2.7 and the
terminology after 9.2.7, 9.3.1, 9.3.2) and 12.6.2 (5); Nocedal–Wright Appendix A ("Rates of
convergence") and (5.36).

## Verdict

**No Lean statement is wrong.** The definitions are the standard notions (as upper bounds, which
is the right choice for a library of convergence theorems). Each bridge restates its source
correctly, with no hypothesis lost; one adds a redundant hypothesis (finding 9), and two state a
weaker rate than the library can already prove (findings 7, 8). **Two sentences in the
documentation are mathematically wrong** (finding 1, the implementation note on `R₁`/`Q₁`), and
one docstring is misleading (finding 11). The other findings concern API shape for later packages,
duplication and wording.

Citations checked and correct: OR 9.1.6 (the relations `Q_p = 0`, `Q_p < ∞` are norm-independent,
so `map_equiv` is a generalization of it), 9.1.8 (`Q_p < ∞ ⇒ O_Q ≥ p`), 9.2.2 (R-factors
norm-independent), 9.3.1 (`R₁ ≤ Q₁` in every norm; the proof is exactly the predicate form), 9.3.2
(first step: `Q_p < ∞ ⇒ R_p < 1`), E 9.1-2 (Q₁ comparison flips between norms; "compare" is the
right word, ours is a stronger example), 12.6.2 (5) `‖x* - x_k‖ ≤ (2α)^{2^k} / (βγ 2^k)`, which equals
the library's `2 (2h)^{2^k - 1} η / 2^k`; NW (5.36), NW Theorems 3.4, 3.5, 11.2, 11.3, 11.5, 6.6, 18.4
as cited by the source theorems. OR's R-terminology (after 9.2.7): R-linear `0 < R₁ < 1`,
R-superlinear `R₁ = 0`, R-quadratic `0 < R₂ < 1`; Q-terminology (after 9.1.8): Q-superlinear
`Q₁ = 0`, Q-linear `0 < Q₁ < 1` *in some norm*, Q-quadratic `O_Q = 2` and `0 < Q₂ < ∞`.

## Findings

### 1. Implementation note: "`ConvergesRLinearly q` is `R₁ ≤ q`" is false; "implies `Q₁ ≤ q`" fails for `q < 0` — **doc (wrong statement)**
Location: `ConvergenceRates.lean`, module docstring, Implementation notes, first bullet (lines 66–73);
also the docstrings of `ConvergesQLinearly` and `ConvergesRLinearly` ("bounds `Q₁` / `R₁` by `q`").
- `ConvergesRLinearly q` is not equivalent to `R₁ ≤ q`: `e k = k qᵏ` (`0 < q < 1`) has `R₁ = q` but
  no `C` with `e k ≤ C qᵏ`; and for `q = 0` the predicate forces the errors to vanish eventually,
  while `R₁ = 0` does not (`e k = 2^(-k²)`). The correct relation is the one the note gives for
  Q-linear: `R₁ < q ⇒ ConvergesRLinearly q ⇒ R₁ ≤ q` (for `q ≥ 0`). The equivalences claimed for
  the others are right: `ConvergesWithQOrder p ⇔ Q_p < ∞` (for `p ≥ 1`, OR's vanishing conventions
  included), `ConvergesRSuperlinearly ⇔ R₁ = 0`, `ConvergesRQuadratically ⇔ R₂ < 1` (with `C`:
  `(C q^{2^k})^{1/2^k} → q`).
- For `q < 0` both `ConvergesQLinearly q` and `ConvergesRLinearly q` hold exactly for eventually
  vanishing errors, where `Q₁ = R₁ = 0 > q`; so "implies `Q₁ ≤ q`" / "bounds `R₁` by `q`" is false
  for negative `q`. (See finding 3 for the cleaner fix.)
Fix: write "`ConvergesRLinearly q` lies between `R₁ < q` and `R₁ ≤ q` (for `q ≥ 0`)", and either add
`0 ≤ q` to the definitions (finding 3) or say "for `q ≥ 0`" in both definition docstrings. The ROADMAP
item and the paper (if it copies this) say "All are upper bounds (`Q₁ ≤ q`, `Q_p < ∞`, `R₁ ≤ q`,
`R₂ < 1`)"; that reads as an equivalence too — say "imply `Q₁ ≤ q`, `R₁ ≤ q`; are `Q_p < ∞`, `R₂ < 1`".

### 2. OR's "Q-quadratic" and "R-quadratic" also have a lower bound; not said — **doc**
Location: docstrings of `ConvergesQQuadratically`, `ConvergesRQuadratically`; Implementation notes.
The note explains the deviation only for Q-linear (`0 < Q₁ < 1`). OR call a process Q-quadratic iff
`O_Q = 2` and `0 < Q₂ < ∞`, R-quadratic iff `0 < R₂ < 1`, R-linear iff `0 < R₁ < 1`; the library's
predicates include the super-quadratic / super-linear cases (as NW's definitions do: NW's Q-quadratic
and Q-order `p` are exactly `ConvergesQQuadratically` / `ConvergesWithQOrder p`, with `x k → x⋆`
assumed in NW's setting). Also OR's "Q-linear" is "`0 < Q₁ < 1` in some norm" (the library's note
drops "in some norm", which is the point of `exists_convergesQLinearly_not_convergesQLinearly_map`).
Fix: one sentence in the note: "Likewise OR's Q-quadratic (`0 < Q₂ < ∞`, `O_Q = 2`), R-linear
(`0 < R₁ < 1`) and R-quadratic (`0 < R₂ < 1`) exclude faster convergence; ours, like NW's
[NW, Appendix A][NW], do not." Cite NW for `ConvergesWithQOrder` and `ConvergesQQuadratically` too
(the name "Q-order `p`" for the upper bound is NW's usage, which also answers the naming question
for `ConvergesWithQOrder`).

### 3. Allow only `q ≥ 0` in `ConvergesQLinearly` / `ConvergesRLinearly` — **design**
Location: definitions (lines 130, 153); `ConvergesRLinearly.max_zero`, the `0 ≤ q` side conditions
of `exists_le_mul_pow`, `mono`, `of_norm_le_mul` (case split).
`ConvergesRQuadratically` already uses `q ∈ Ico 0 1`; the linear predicates accept any `q < 1`,
which makes negative factors junk values (finding 1) and costs `max_zero` and several case splits.
NW use `r ∈ (0, 1)`. Later packages (L-BFGS R-linear, trust region, Newton–CG) will always have
`q ≥ 0` at hand. Fix: `q ∈ Ico 0 1` (or `0 ≤ q ∧ q < 1`) in both definitions, delete `max_zero`,
drop the `hq : 0 ≤ q` arguments; bridges supply `0 ≤ q` (all have it already: `hq0` in
`inexactNewton_tendsto`, `hρ0` in CG, `hr0` in steepest descent). Cheap now, expensive after
M18-B…N use the API. If kept as is, at least fix the docstrings (finding 1).

### 4. Names: consider Mathlib's `…With` convention for the factor — **design (optional)**
Mathlib marks a constant that is an upper bound by `With` (`LipschitzWith K`, `HolderWith`,
`ContractingWith`, `AntilipschitzWith`). `ConvergesQLinearlyWith q x x⋆` / `ConvergesRLinearlyWith q`
would say at the call site that `q` is a bound, not the rate, which was a stated concern of the
brief. `ConvergesWithQOrder p` is fine (NW's usage, finding 2). Decide before later packages use
the names; otherwise keep, the docstrings are clear.

### 5. Duplication: `tendsto_of_isLittleO_sub` duplicates `ConvergesQSuperlinearly.tendsto` — **minor (docking)**
Location: `QuasiNewton.lean:943` vs `ConvergenceRates.lean:292`.
The statements are definitionally equal (`ConvergesQSuperlinearly` unfolds to the hypothesis), with
two separate proofs. AGENTS.md: "prove each result once"; the brief asked to reuse rather than
duplicate. `ConvergenceRates` imports only Mathlib, so `QuasiNewton` can import it. Fix: prove
`tendsto_of_isLittleO_sub` as `ConvergesQSuperlinearly.tendsto hsup` (or deprecate it in favour of
the new name and update its two uses in `QuasiNewton.lean`). Optionally the inline `hep`
(`x k - x⋆ = O(p k)`) in `dennisMore_of_isLittleO_sub` can come from
`ConvergesQSuperlinearly.isEquivalent_norm_sub` (`.symm.isBigO` gives `‖x k - x⋆‖ = O(‖p k‖)`), but
leaving it is defensible; the ROADMAP item should then mention `tendsto_of_isLittleO_sub` as well
(it currently mentions only the inline step).

### 6. Missing API that later packages will need: powers in the domination lemmas — **design**
Location: `of_norm_le_mul` lemmas.
- L-BFGS (Liu–Nocedal, package K) and the PL/steepest-descent rates give R-linear convergence of the
  *values* `f (x k) - f⋆ ≤ C rᵏ`; the iterates follow from `m/2 ‖x - x⋆‖² ≤ f x - f⋆`, i.e. a bound
  `‖y k - y⋆‖ ≤ K ‖x k - x⋆‖ ^ a` with `a = 1/2`, giving factor `r ^ a`. Self-concordant Newton
  (package L) compares local norms and decrements similarly.
Fix: add `ConvergesRLinearly.of_norm_le_mul_rpow` (`0 < a`, `0 ≤ q`: factor `q ^ a`), and the same for
`ConvergesRSuperlinearly` and `ConvergesRQuadratically` (factor `q ^ a`); the current lemmas are the
case `a = 1`. Also useful and cheap: `convergesRSuperlinearly_iff_forall_convergesRLinearly`
(∀ `q ∈ (0, 1)`), which removes the duplicated `q < 1 / q ≥ 1` case split in
`ConvergesRSuperlinearly.of_norm_le_mul` and `ConvergesQSuperlinearly.convergesRSuperlinearly`.

### 7. Damped Newton bridge states a weaker rate than BV's and than the library can prove — **design**
Location: `IsDampedNewtonRun.convergesRQuadratically_gradient` (Bridges, line 371); ROADMAP
"(gradients R-quadratic)".
BV, Section 9.5.3, prove the one-step bound (9.33)/(9.34)
`‖∇f(x⁺)‖ ≤ L/(2m²) ‖∇f(x)‖²` in the pure Newton phase, i.e. **Q-quadratic** convergence of the
gradients. The library has it publicly: `dampedNewton_norm_le` (DampedNewton.lean:505, "[BV, (9.33)]"),
and `exists_quadratic` gives `t (k₀ + j) = 1` (unit steps) and the sublevel-set membership needed
for `hm`. Fix: state `ConvergesQQuadratically (fun k ↦ f' (x k)) 0` (convergence from the
R-quadratic bound already proved, the constant `L / (2 m²)` from `dampedNewton_norm_le`), keep the
R-quadratic form as a corollary or drop it. Also worth a bridge: the iterates converge R-quadratically
to the minimizer, by `norm_sub_le_of_hessian` (`‖x - x⋆‖ ≤ ‖f' x‖ / m`) and `of_norm_le_mul`
(needs a minimizer `x⋆` in `S`, which strong convexity on the closed sublevel set gives, or as a
hypothesis `f' xs = 0`). If not done, the ROADMAP item should say that the Q-quadratic form was not
derived.

### 8. Uniformity of the constant and "for all `k`" are lost in the bridges — **design (record)**
Location: `exists_forall_newtonSeq_convergesQQuadratically`, `sqp_convergesQQuadratically`,
`inexactNewton_convergesQLinearly`, `inexactNewton_convergesQLinearly_of_lt_one`.
The sources give one `C` for all starting points of the ball (`∃ C, ∀ x₀`) and bounds for *all*
`k` from `0`; the predicates are `∃ C, ∀ᶠ k` per sequence. This is inherent to the vocabulary and
fine for qualitative statements, but complexity results (packages L, M, N: region of quadratic
convergence, iteration counts) need the uniform/explicit forms. Fix: one sentence in the module
docstring of `ConvergenceRates.lean` (the note "none fixes the constant `C`" could add "nor makes it
uniform over starting points, and the bounds hold eventually, not from `k = 0`"); DESIGN.md §5
should say that theorems keep their explicit forms and add a rate corollary (see finding 12).

### 9. Steepest-descent bridge adds a redundant hypothesis `hr0 : 0 ≤ r` — **minor**
Location: `steepestDescent_exact_convergesQLinearly` (Bridges, line 488).
The source `steepestDescent_exact_eventually_sub_le` has no `0 ≤ r` and no `r < 1`. `r < 1` is
needed for the predicate (`r² < 1`); `0 ≤ r` follows from `hr` whenever `M ≥ m`, which holds unless
`H` is trivial (the source itself does this case split, LineSearchRates.lean:829). As stated the
bridge has a hypothesis the source does not. Fix: drop `hr0` (case `M < m`: `H` is trivial, errors
are `0`, and `r² < 1` needs only `-1 < r`, which you can also require instead as `|r| < 1`), or
keep it and say in the docstring that it is implied for nontrivial `H`. With finding 3 (`q ≥ 0`) the
factor `r ^ 2 ≥ 0` is automatic.

### 10. `inexactNewton_convergesQLinearly_of_lt_one`: unproved claim in the docstring — **doc/minor**
Location: Bridges, line 269–271: "although in that norm it need not converge Q-linearly with
factor `q`".
The claim is true (e.g. `r = J x` linear with `J = diag(1, ε)`: residual vectors `s` with
`‖s‖ ≤ η ‖J x‖` can map `(t, 0)` to `(0, η t / ε)` and back, so in `‖·‖` the errors are not even
Q-linear), but it is neither proved nor cited. Fix: cite NW's remark after Theorem 11.3 /
Dembo–Eisenstat–Steihaug, or soften to "Q-linearity with factor `q` in the norm of `E` is not
claimed", or formalize the 2-D example (cheap with
`exists_convergesQLinearly_not_convergesQLinearly_map` as a model).

### 11. `tendsto_norm_sub_div`: "used for … `dennisMore_of_isLittleO_sub`" is misleading — **doc**
Location: `ConvergenceRates.lean`, lines 491–494.
The library's proof of `dennisMore_of_isLittleO_sub` does not use this lemma (it uses an inline
`O`-bound). Fix: "(in [Dennis–Moré] the lemma serves the necessity part of their characterization;
the library's `ConvexAnalysis.dennisMore_of_isLittleO_sub` needs only `x k - x⋆ = O(p k)`)". If the
paper is at hand, give the lemma number (I believe Lemma 2.1 of Dennis–Moré 1974, not verified;
per AGENTS.md only after checking). Also `isEquivalent_norm_sub` holds in a seminormed group but
`tendsto_norm_sub_div` asks for `NormedAddCommGroup`; with `hne : ∀ᶠ k, ‖x k - x⋆‖ ≠ 0` it would hold
in the seminormed setting of the file (minor, optional).

### 12. DESIGN.md not updated — **doc**
Location: `DESIGN.md` §5, line 178 ("Superlinear convergence is `(fun k ↦ x (k + 1) - x⋆) =o[atTop] …`").
The package introduces the vocabulary that M18-B, J–N and M19 are meant to use (ROADMAP: "used by
B, J–N and M19"), but DESIGN.md does not mention it. Fix: extend that sentence: "Rates are the
predicates of `ConvergenceRates.lean` (`ConvergesQSuperlinearly` is this `=o` form; Q-/R-linear
with a factor, Q-order, Q-/R-quadratic, R-superlinear; all upper bounds, eventually, with an
unspecified constant). New local theorems keep their explicit bound and add a rate corollary."

### 13. `ConvergesWithQOrder p` for `p < 1` — **minor**
OR define `Q_p` only for `p ≥ 1`; for `p ≤ 0` the predicate is junk (`‖·‖ ^ p` is `rpow`, `0 ^ p = 0`
for `p < 0`, `= 1` for `p = 0`), and "Ortega–Rheinboldt's `Q_p < ∞`" in the docstring is meaningful only
for `p ≥ 1`. No lemma is wrong (all relevant ones assume `p > 1` or `0 < p'`). Fix: say "for `p ≥ 1`
this is OR's `Q_p < ∞`" in the docstring.

### 14. Citation style — **minor**
`[Ortega–Rheinboldt, 9.3.1][OrtegaRheinboldt1970]`: OR number their results without the word
"Theorem", so the form is defensible; AGENTS.md's pattern is `[BC, Theorem 5.5][BC]`. Pick one and use
it consistently (the Bridges file writes "Theorem 12.6.2", where OR's own label is "12.6.2.
Newton–Kantorovich Theorem", so that one is fine). `newton_kantorovich_convergesRLinearly` also
concludes R-quadratic convergence; a name like `newton_kantorovich_convergesRLinearly_and_quadratically`
is long, the current one is acceptable, but the docstring's first words already say both.

## Checked and fine (no action)

- Definitions vs. OR/NW: Q-superlinear (`=o`) agrees with OR's `Q₁ = 0` including the vanishing
  conventions in a normed group (an `=o` bound with `e k = 0` at a large `k` forces all later errors to
  vanish, so OR's "+∞ otherwise" case never meets the predicate). R-superlinear as "`C qᵏ` for every
  `q > 0`" is exactly `R₁ = 0`. The claimed converse for NW's domination form of R-superlinear (via
  `r_k = sup_{j ≥ k} e_j^{1/j}`, `ν_k = r_kᵏ`, `ν_{k+1} ≤ r_{k+1} ν_k`) is correct.
- Relations: all proofs read correctly; `ConvergesQQuadratically.convergesRQuadratically` (with
  `D = max C 1`, `a (k+1) ≤ a k²`) and `convergesRQuadratically_of_forall_le` (re-indexing via
  `q ^ (1/2^K)`) are right.
- Counterexamples: `2⁻ᵏ`/`4⁻ᵏ` (ratio `2^(k-1)` at odd `k`) and the max-norm example (the error
  doubles at even `k` in the norm `max |a| (4|b|)`) are correct, and stronger than E 9.1-2
  (Q-linear in one norm, no factor at all in the other).
- Bridges: Newton (3.5, 11.2), affine covariant (`ωρ < 2/3` turns `ω e² / (2(1 - ω e))` into
  `3ω/2 e²`), Kantorovich (`h = 1/2`: `2η/2ᵏ`, factor `1/2`; `h < 1/2`: `(2h)^{2^{1+j}-1} ≤ (2h)^{2^j}`),
  inexact Newton (i)–(iii) and DES, Broyden, BFGS, SQP, CG (`A`-norm, factor `(√κ-1)/(√κ+1)`, the
  finite-dimension caveat is honestly stated), interval Newton (diameters Q-quadratic; points R-quadratic
  via `dist ≤ diam`), steepest descent (values ≥ `f x⋆` near the minimizer) — each uses exactly the
  source's hypotheses, except finding 9.
- NonVacuity: the examples are genuine (non-terminating sequences; Newton on `x + x³` from `1/4`
  never hits `0`), and cover the brief's list.
- Module docstrings follow the section order of AGENTS.md; all cited keys exist in
  `docs/references.bib` (OrtegaRheinboldt1970, SunYuan2006, NW, BV, TW, DemboEisenstatSteihaug1982,
  DennisMore1974); Mathlib search recorded.

## Proof simplifications (second priority)

- With `q ≥ 0` in the definitions (finding 3): `max_zero` and the negative-`q` branches of
  `ConvergesQLinearly.convergesRLinearly` and `ConvergesRLinearly.of_norm_le_mul` disappear.
- `convergesRSuperlinearly_iff_forall_convergesRLinearly` (finding 6) shortens two proofs.
- `ConvergesQQuadratically.of_norm_le_mul`, `.map_equiv` go through `ConvergesWithQOrder`; fine.
