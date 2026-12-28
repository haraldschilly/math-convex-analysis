# Review of M26-E

Commit 3ddec78. I found no false theorem and no vacuous one. The main results are correct, are at least as strong as Clarke's, and pass the usability tests. The findings concern one wrong sentence in `FINDINGS.md`, gaps in the API, missing credits and out-of-date prose.

## Findings

### 1. `FINDINGS.md:939`: the entry on Theorem 7.1.1 misdescribes the gap (must fix)

The entry says that "the domain of the inverse is an arbitrary neighborhood `U` of `x₀`". On p. 255 the inverse `G` is defined on `V = F(x₀) + (rδ/2)B`. `U` is the neighborhood on which `G(F(u)) = u` is claimed, chosen as any neighborhood of `x₀` with `F(U) ⊆ V`.

The gap itself is real. `G` takes values in `x₀ + rB`, so `G(F(u)) = u` fails for any `u ∈ U` outside that ball.

*Proposal:* "At the end of the proof (p. 255) the neighborhood `U` in (i) is any neighborhood of `x₀` with `F(U) ⊆ V`. It must also lie in the ball `x₀ + rB` in which `G` takes its values; otherwise `G(F(u)) = u` can fail."

### 2. The quantitative content is lost: no usable Lipschitz constant, no uniform bound for the inverses

- `exists_forall_mul_norm_sub_le` and `exists_openPartialHomeomorph_of_bijective` give only some `m` and some `L`.
- The proof gives more. If `m ‖v‖ ≤ ‖A v‖` for all `A ∈ clarkeJacobian F x`, then for every `m' < m` there is a neighborhood of `x` on which two bounds hold:
  - `m' ‖v‖ ≤ ‖A v‖` for all Jacobians at all its points;
  - `m' ‖y - z‖ ≤ ‖F y - F z‖`.
- So every `L > 1/m` is a Lipschitz constant of the inverse near `F x`. I proved this lower bound in scratch from the public API in about 25 lines.
- The first of the two bounds exists in the library only inside the **private** `exists_ball_mul_norm_le`. The public `eventually_forall_bijective` gives bijectivity near `x` without a bound on `‖A⁻¹‖`. That uniform bound is the first lemma of any local convergence proof for semismooth Newton methods, and ReasBook proves it for that purpose (`exists_ball_bound_of_generalizedJacobian_nonsingularAt`).

*Proposal:*
- Make a public lemma with `m' < m` and derive the existing ones from it.
- Add `L` to the inverse function theorem, or a variant with a given `m`.

### 3. A possible finding in Winston–Kolter, Theorem 2, was missed

The arXiv version (2006.08591) takes `J` to be the Clarke generalized Jacobian of the activation. For `I - W ⪰ m I` it adds that "this derivative always exists".

- **Existence.** The proof shows only that `I - J W` is invertible. For `n = 1`, `W = 0`, ReLU and bias `θ`, the equilibrium is `max θ 0`, which is not differentiable at `0` (checked in Lean).
- **Choice of `J`.** For one chosen `J` the formula need not even give an element of the generalized Jacobian. See the example in finding 4.

The package formalizes the correct version but describes the source only as "writes the derivative with a generalized Jacobian".

*Proposal:*
- Add an entry to `FINDINGS.md`: the formula holds where the activation is differentiable at the point; at kinks it holds as the inclusion proved here.
- Word it mildly. The paper is informal at this point, and one can read the sentence as a claim about the inverse only.

### 4. `ConservativeJacobian.lean`: strictness is claimed in one place and called open in two others

The implementation notes say that `(I - D W)⁻¹ D (…)` for one `D` "need not lie in the generalized Jacobian of the equilibrium". The same docstring ("Left out") and `ROADMAP.md` leave equality or strictness open. The claim is true, no proof or example is given, and it settles the question.

**Example** (checked by hand, not in Lean):
- Take `H = ℝ³`, `R` the componentwise ReLU, `W v = (0, 0, v₁ - v₂)`, `c θ = (θ, -θ, 1)`, `θ₀ = 0`.
- `I - W` is strongly monotone with `m = 1 - √2/2`.
- Near `0` the equilibrium is `(θ⁺, (-θ)⁺, 1 + θ)`, so the third component of every element of its generalized Jacobian is `1`.
- The matrices `D = diag(s, t, 1)` with `s, t ∈ [0, 1]` all lie in the Jacobian of `R`. They give the third component `s + t`, which is `2` for `s = t = 1`.

So the inclusion can be strict.

*Proposal:* add this example and correct the "Left out" lists. Failing that, weaken the sentence.

### 5. Clarke's own remarks are not credited

- `forall_mem_jacobianLimits_abs_bijective_and_not_injOn` is the counterexample of [Clarke, Remark 7.1.2 (ii)], `|x|` at `0`. Neither the docstring nor the module text says so, and it reads as the library's own observation.
- `absMixMap` and `mem_clarkeJacobian_absMixMap_iff` are Remark 7.1.2 (iii), including the computed Jacobian. The docstring cites only "Section 7.1", which the index of cited results ignores.
- `exists_implicitFunction_of_bijective` is called "sharper than the corollary". Clarke states the version for all values `u` near `0` himself, in the last sentence of the corollary's proof (p. 256). What the library adds is local uniqueness. The docstring should say both.

### 6. Statements about other libraries

- **Wrong file for PaperLib.** `ClarkeJacobian.lean` attributes the sum and chain rules for matrices and `clarkeJacobian_subset_convexHull_avoid` to PaperLib's `ClarkeJacobian.lean` and `ClarkeMeanValueExt.lean`. At a83cc06 all of them are in `ClarkeInverse.lean` (lines 826, 1166 and 762).
- **"Nothing is adapted" is only partly convincing.**

| Result | Comparison with PaperLib and OptimizationDynamics | Attribution |
|---|---|---|
| Null sets | smooth bump along a map `T` and Fubini here, integration over cubes in PaperLib | not due |
| Inverse theorem | mean value theorem for matrices and metric regularity here; PaperLib uses separating functionals, a finite cover and invariance of domain, OptimizationDynamics minimizes the distance | not due |
| `clarkeJacobian_comp_subset` | same steps as PaperLib in the same order: null set of non-differentiability, shifted sequence, `choose` from the same pointwise lemma, a subsequence of the pairs in a product of closed balls, uniqueness of limits | one line advisable |
| `exists_mem_convexHull_clarkeJacobian_sub_eq` | same separation proof as PaperLib; the brief sketches this route too | one line advisable |

  These arguments are standard, and I cannot tell whether they were copied. Since the files were read beforehand, I suggest: "the passage to the limit in the chain rule and the mean value theorem follow the same steps as PaperLib".
- **ReasBook.** I searched the text of all Lean and Markdown files on `v4.26.0` (1ca46da), `v4.29.0` (48fd4b9), `v4.32.0` (73c2972) and `v4.32.2` (8b8ff89). There are no hits for generalized or Clarke Jacobians or for inverse functions of Lipschitz maps. On `v4.30.0` only Sun–Yuan, Chapter 14, has them. "Searched by file name only" can be replaced by this.

### 7. Out-of-date prose

- `EquilibriumNetwork.lean:152` still says that generalized Jacobians at kinks are "not formalized". It should point to `ConservativeJacobian.lean`.
- The coverage row for Clarke in `ROADMAP.md` lost "generalized Jacobians (2.6)" and "inverse functions (7.1)" from its list of gaps, but the percentages did not change. Recount or say why.
- `fderiv_mem_of_ae_mem`: "For cubes in `ℝⁿ` compare [Fabian–Preiss, Remark 2]" is inaccurate. Remark 2 does not speak of cubes. It says that the proof rests on the Gauss–Green theorem, which shows a "Denjoy property". Drop "For cubes in `ℝⁿ`".
- `clarkeJacobian_comp_eq_of_hasStrictFDerivAt_outer` cites 2.6.6 only in its second sentence, so the index lists it under "mentioned by". Move the citation to the first sentence.

### 8. Missing lemmas (in order of use)

1. **Inner linear surjections.** For surjective linear `T`, `clarkeJacobian (g ∘ T) x = {B ∘ T | B ∈ clarkeJacobian g (T x)}`. Only `⊆` is there. I proved `⊇` in scratch in about 20 lines. It covers projections and changes of coordinates. For real-valued functions the library has the surjective case (`clarkeSubdifferentialDual_comp_eq_of_surjective`).
2. **Equality for separable activations.** `clarkeJacobian_separableActivation_subset` states only `⊆`. Equality holds, because the coordinates can be approached independently, as in `clarkeJacobian_prodMap`. A finite-product version of that theorem would give it.
3. **Networks in the parameters.** The inclusion is stated for the input only. `isConservativeMap_paramBackpropJacobians` gives the version for training in one line.
4. **Separable equilibrium.** No corollary combines the diagonal form of `D`, with entries in `[0, 1]`, with the equilibrium theorem. That is the case Winston and Kolter treat.
5. **Small rules.** There is no `clarkeJacobian_neg`. `clarkeJacobian_const_smul` needs the Lipschitz hypothesis only for `c = 0`.

**What later packages will miss:**
- *Package D:* the estimate for level sets as a distance, `infDist y {z | F z = F x} ≤ m ‖F y - F x‖`. It follows quickly from `exists_eq_and_norm_sub_le_of_surjective`. Items 1–5 of D are otherwise not blocked.
- *M25:* the same theorem in the `infEDist` form for all `(y, w)`, and surjectivity of the Jacobians at nearby points. Only bijectivity has a lemma for nearby points. Scalarization with limiting subgradients, needed for coderivatives, is rightly left to M25.
- *Semismooth Newton:* finding 2, and the fact that directional derivatives have the form `A h` with `A ∈ clarkeJacobian F x`.

## Checked and found correct

**Definitions**
- Without differentiability near `x` the Jacobian is empty, so "for all `A`" would be vacuous. Every theorem with such a hypothesis also assumes that `F` is Lipschitz near `x`.
- On a zero-dimensional domain the Jacobian is `{0}`. Both facts are checked in Lean.

**Comparison with Clarke**

| Clarke | Result |
|---|---|
| 2.6.1, 2.6.2 (a)–(c), (e) | match; (d) with the constant of `F` instead of those of the components, as the docstring says |
| 2.6.4 | contained in the result on null sets, which also holds for the matrices |
| 2.6.5 | matches; needs `F` Lipschitz only near the points of the segment |
| 2.6.6 | inclusion with the hull, equality without it for `g` strictly differentiable at `F x` |
| Corollary to 2.6.6 | inclusion for matrices, stronger than for `A v`; equality under strict differentiability instead of `C¹` |
| Corollary to 6.6.1 | contained; surjective elements and base points near `x` are more general |
| 7.1.1 and its corollary | match, plus an open source and image, uniqueness and inclusions for the Jacobians |

**Comparison with Mathlib:** the inverse theorem has the form of Mathlib's `toOpenPartialHomeomorph`. That the dimensions agree is derived, not assumed.

**Usability tests in Lean, all successful**
- `(|x| + y, 2x + |y|)`: local inverse, injectivity, open image, Lipschitz inverse, inclusion for its Jacobian.
- `|x| + 2y + |y| = 0` solved for `y`, with uniqueness near `0`. The calculus rules compute the Jacobian without returning to sequences.

**`FINDINGS.md`**
- The slip in 2.6.6 is on p. 73 ("strictly differentiable at x"), and the proof on the same page uses `F(x)`. "A misprint without consequences" is fair.
- Clarke does leave the null-set question open on p. 71. Fabian and Preiss (1987) prove the independence as described. Nazarov et al., Lemma 31, credit Warga, Theorem 4. The data for Fabian–Preiss and Warga match DML-CZ and Crossref.

**`ConservativeJacobian.lean`**
- The statements say what the docstrings say. The Bolte–Pauwels citation (Corollary 1) and the number of the Winston–Kolter theorem (arXiv version) are right.

**Removed lemma `sub_le_of_ae_inner_gradient_le`**
- Nothing is lost but the name. The old statement follows from `sub_le_of_ae_fderiv_le` in two lines (checked), and nothing in the repository uses it. The new lemma needs neither an inner product nor completeness.

**Axioms**
- The inverse function theorem and the equilibrium theorem use only the three standard axioms.

## Not checked

- Warga (1981) itself; the credit to it rests on Nazarov et al.
- The 1990 reprint of Clarke's book, for whether the slip in 2.6.6 was corrected there.
- The full build, the vacuity scan, `NonVacuity.lean`, the website checks and con-leche. I used the existing build and two scratch files.
- The proof of the core lemma `sum_apply_le_of_ae_sum_lineDeriv_le` line by line; I read its structure and rely on Lean.
- The example in finding 4 and the equality for separable activations in finding 8, in Lean.
- The searches for open Mathlib pull requests and the statement on optlib.
- Overlap of the prose with the book by `tools/text_overlap.py`; nothing stood out in reading.
