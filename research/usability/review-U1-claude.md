# Review of commit 9454702 (U1: worked examples and `GETTING_STARTED.md`) by an independent Claude agent

**Verdict.** The mathematics and the new lemmas are correct, and I solved all three newcomer tasks. Two statements in the texts are false: a claim about what Mathlib lacks, and the dot-notation rule. One check has a gap: native computation passes in an anonymous `example`.

## Part 1: the three tasks

All three final files compile without errors or `sorry`.

### (a) Linear program: solved, optimality almost at once, the value with a detour
max 3x+2y subject to x+y≤4, x+3y≤6, x≤3, x,y≥0. The optimum is (3,1) with prices (2,0,1). Copying the pattern of `LinearProgram.lean` worked on the first try.

```lean
theorem opt : IsMaxOn (fun x ↦ c ⬝ᵥ x) {x | 0 ≤ x ∧ A *ᵥ x ≤ b} ![3, 1] := by
  refine (lp_le_isMaxOn_and_isMinOn_of_eq A b c (y := ![2, 0, 1]) ?_ ?_ ?_ ?_ ?_).1
  -- each goal: simp only [Pi.le_def, Fin.forall_fin_succ]; norm_num [A, b, c, …]
have h : IsGreatest ((fun x ↦ c ⬝ᵥ x) '' {x | 0 ≤ x ∧ A *ᵥ x ≤ b}) 11 :=
  ⟨⟨_, hf, hv⟩, forall_mem_image.2 fun z hz ↦ (opt hz).trans_eq hv⟩
exact h.csSup_eq
```

- **The value as a number.** I wanted "the optimal value is 11". No example says this, and `exact?` on `sSup … = 11` timed out. I had to build `IsGreatest` by hand.
- **The other common form.** For `min d ⬝ᵥ x` subject to `G x ≥ h`, `x ≥ 0`, `exact?` found nothing. The theorem is there only as the dual half with `Gᵀ`:

```lean
have := (lp_le_isMaxOn_and_isMinOn_of_eq Gᵀ d h hy (by rwa [mulVec_transpose]) hx
  (by rwa [vecMul_transpose]) e.symm).2
simpa only [vecMul_transpose] using this
```

### (b) Constrained convex problem: solved, the longest search
min (x−2)²+(y−1)² subject to x+y≤1, x≥0, with solution (1,0). I also did min (x−3)²/2+|x| at 2.

- **Finding the theorem.** The page and the examples show no constrained convex problem. I found the theorems by searching for `isMinOn`, which gave well over 100 hits, and then reading five files.
- **KKT route.** `isMinOn_of_kkt` works, but it forces equality data `A = 0`, `b = 0`, and then a change of the feasible set.
- **Normal-cone route.** This one was short:

```lean
theorem viaNormal : IsMinOn (fun x ↦ (f x : EReal)) C xs := by
  refine isMinOn_of_mem_subdifferential_neg_mem_normalCone (u := !₂[-2, -2]) ?_ ?_
  · rw [mem_subdifferential, hasSubgradientAt_coe_iff]; intro y
    simp [f, xs, PiLp.inner_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (y 0 - 1), sq_nonneg (y 1)]
  · refine mem_normalCone.2 ⟨by simp [C, xs], fun y hy ↦ ?_⟩
    simp [xs, PiLp.inner_apply, Fin.sum_univ_two]; linarith [hy.1]
```

- **Properness.** In the one-dimensional problem, `exact?` could not prove `IsProper` for a real-valued function. I copied the anonymous constructor from `ConvexFunctions.lean`.
- **Late discovery.** `IsKKTPoint.isMinOn_of_convex` probably fits best, but I found it only while doing task (c). I did not try it.

### (c) Rate of gradient descent: solved, found in one search
f(x) = (x₀−1)²/2 + 2x₁², L = 4, step 1/4, start 0.

```lean
example (N : ℕ) : f (gd (N + 1)) ≤ 2 / (N + 1) := by
  have h := gradientDescent_rate conv grad lip (γ := 1 / 4) (by norm_num) (by norm_num)
    (x := gd) (fun _ ↦ rfl) !₂[1, 0] N
  …
```

- **The name.** `gradientDescent_rate` turned up in a search for `_rate`. The naming rule on the page ("the conclusion comes first") would not lead there.
- **Where the work was.** Applying the theorem took one line. Proving the gradient, the Lipschitz bound and the convexity took most of the file.
- **What helped.** The gradient pattern in `NonlinearProgram.lean` was needed and good. There is no `HasFDerivAt.div_const`, so I used `mul_const`.

## Part 2: findings, ordered by importance for users

1. **The dot-notation rule is false as written.** *Wrong.* `GETTING_STARTED.md`, "Find a theorem".
   - The page says a theorem whose first hypothesis is `hf : ConvexFun f` can be used as `hf.…`. That holds only if its name starts with `ConvexFun.`.
   - `hf.isMinOn_add_comp_iff` fails with "The environment does not contain `Function.isMinOn_add_comp_iff`". `gradientDescent_rate` cannot be used this way either.
   - *Fix:* "A theorem named `ConvexFun.foo` can be used as `hf.foo` for `hf : ConvexFun f`."

2. **No path to constrained convex problems or first-order methods.** *Obstacle for users.* `GETTING_STARTED.md`.
   - *Fix:* add a table "I want to prove … / use":

   | Goal | Theorem |
   |---|---|
   | optimality for a linear program | `lp_le_isMaxOn_and_isMinOn_of_eq` |
   | optimality for lasso | `isMinOn_lasso_iff` |
   | a convex constraint set | `ConvexOn.isMinOn_iff_neg_mem_normalCone_of_hasGradientAt`, `isMinOn_of_mem_subdifferential_neg_mem_normalCone` |
   | convex constraints with multipliers | `isMinOn_of_kkt`, `IsKKTPoint.isMinOn_of_convex` |
   | a convex quadratic program | `IsQPKKTPoint.isMinOn` |
   | rates | `gradientDescent_rate`, `acceleratedGradient_rate`, `ista_rate`, `fista_rate` |

   - Also say that theorems on methods are named after the method. A short constrained convex example would close the largest gap.

3. **The conventions for constraints are missing, and the one for gradients is incomplete.** *Obstacle for users.* `GETTING_STARTED.md`, "The setting".
   - Nonlinear programs use `c i x ≥ 0`. The convex KKT theorems use `g i x ≤ 0` and `A x = b`. The page mentions neither.
   - The page says gradients are separate functions `f'`. But `IsKKTPoint`, `LICQAt` and `criticalCone` use Mathlib's `gradient f x`, which is why the example rewrites with `(hasGradientAt_f _).gradient`.
   - *Fix:* two sentences, one naming `HasGradientAt.gradient` as the bridge.

4. **`IsMinOn f S x` does not say that `x ∈ S`.** *Documentation.*
   - `optimal` in `LinearProgram.lean` is described as "The plan is optimal", but feasibility is the separate theorem `x_feasible`. The library's own docstring of `isMinOn_of_kkt` gives this warning; the page does not.
   - *Fix:* add the sentence to "The setting", and "with `x_feasible`" to the docstring of `optimal`.

5. **The library says Mathlib lacks a bound that Mathlib has.** *Wrong.* `ConvexAnalysis/Lasso.lean`, implementation notes; the search summary in `ROADMAP.md` is affected too.
   - The pinned Mathlib has `Matrix.l2_opNorm_le_frobenius_norm` in `Mathlib/Analysis/CStarAlgebra/Matrix.lean`.
   - `norm_toEuclideanLin_sq_le` is still useful, because Mathlib's version uses scoped matrix norms. Its proof can rest on Mathlib. This compiles with `import ConvexAnalysis`; the narrower import for `Lasso.lean` is not tested:

   ```lean
   have h : ‖LinearMap.toContinuousLinearMap (toEuclideanLin A)‖ ≤ _ :=
     A.l2_opNorm_le_frobenius_norm
   rw [frobenius_norm_def, ← Real.sqrt_eq_rpow] at h
   have h0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
     Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
   rw [← Real.le_sqrt (norm_nonneg _) h0]
   simpa using h
   ```

   - *Fix:* correct both texts, and use this proof or explain why not.

6. **Native computation passes the checks in an anonymous `example`.** *Wrong (gap in a check).* `verify/check_sources.sh`, `verify/examples.sh`.
   - I added this to an example file in a separate copy, and both scripts passed:

   ```lean
   set_option trustEvalAsAxioms true in
   example : (10 : Nat) ^ 5 = 100000 := by decide +native
   ```

   - As a named theorem it is caught by the axiom check. Without the option, Lean itself rejects it. The text search looks only for `native_decide`, so `verify/NonVacuity.lean` should have the same gap.
   - *Fix:* add `trustEvalAsAxioms` and `\+native` to the forbidden patterns in all three searches.

7. **The text on a project with its own Mathlib is inaccurate for an older Mathlib.** *Documentation.* `GETTING_STARTED.md`.
   - The page says the library is then compiled with "a Mathlib and a Lean it was not tested with". According to Lake's source, `lake update` takes the newest toolchain among the project and its direct dependencies.
   - So with an older Mathlib the project moves to *this library's* Lean, and the user's own Mathlib meets a Lean it was not made for. I read this in the source and did not try it.
   - *Fix:* say that `lake update` may raise `lean-toolchain`, that the old Mathlib may then not build or have no usable cache, and that the file should be committed first. The recommended remedies are right.

8. **The value of a linear program, and the `≥` form.** *Missing lemma.* `ConvexAnalysis/LinearProgramming.lean`.
   - *Fix:* add a certificate for `min c ⬝ᵥ x` subject to `b ≤ A *ᵥ x`, `0 ≤ x` (proof in task (a)).
   - Add `IsGreatest … 600` to `LinearProgram.lean`, so the example ends with the optimal value.

9. **`IsProper` for a real-valued function.** *Missing lemma.*
   - A search for the anonymous constructor finds it on 14 lines, two of them in this commit (`isMinOn_lasso_iff` and `ConvexFunctions.lean`).
   - *Fix:* add `isProper_coe [Nonempty α] (f : α → ℝ) : IsProper fun x ↦ (f x : EReal)` to `Basic.lean` and list it in the bridge table. A matching lemma for lower semicontinuity of a continuous real function would replace a similar pattern on 16 lines.

10. **`isMinOn_of_kkt` without equality constraints.** *API.* `ConvexAnalysis/KKT.lean`.
    - *Fix:* a corollary for `{y | ∀ i, g i y ≤ 0}`, preferably also with gradients.

11. **`hasGradientAt_of_hasFDerivAt` is in the wrong file.** *API.*
    - It is basic calculus but sits in `NonlinearProgramming.lean`. A user who imports only `Gradient.lean` or `Algorithms.lean` does not get it.
    - *Fix:* move it to `Gradient.lean`, together with `hasGradientAt_iff_hasFDerivAt_innerSL`.

12. **`le` names two different linear programs.** *API.*
    - `lp_le_…` means `A x ≤ b, x ≥ 0`, while `exists_lp_strong_duality_le` means `A x ≤ b` with `x` free.
    - *Fix:* cross-reference them in the docstrings. Strong duality for the first form is still missing, as the roadmap says.

13. **Small overclaims in `Examples/Lasso.lean`.** *Documentation.*
    - "With the penalty it is `(0, 1)` … We prove this": the file proves that `(0, 1)` is a minimizer, not the only one.
    - "The step size `γ` must satisfy `γ ‖A‖² ≤ 1`": this is the hypothesis of these theorems, not a limit of the method.
    - *Fix:* "a solution is", and "the theorems below assume".

14. **Names outside Lean blocks are not checked.** *Documentation (check).* `verify/check_sources.sh`.
    - I changed a name in the bridge table to a nonexistent one, and separately added a false block fenced as `lean4`. Both passed.
    - The theorem names I looked up from the page all exist today.
    - *Fix:* `#check` the backticked names in a script, and reject other Lean fences.

15. **Nits.** *Documentation.*
    - `NonlinearProgram.lean` has 173 lines against "about 150" in the brief. The conversion `hsosc` causes part of this; an SQP theorem with Hessians would remove it.
    - `site/build.py` does not list `GETTING_STARTED.md` yet; that belongs to U2.

## What is in order
- **Examples.** I recomputed the figures by hand: LP values and prices, least-squares fit, residual correlations, both rates, the Hessian and the Lipschitz constant 22. Apart from items 4 and 13, the comments match the statements, and the files read well from top to bottom.
- **"Several seconds"** for the two-variable bound is fair: the kernel took 8.8 s here.
- **New lemmas.** They are correct and non-vacuous, since the examples apply them. `hμ : 0 ≤ μ` in `isMinOn_lasso_iff` is needed. I found no other duplicates in my searches.
- **Scripts.** The checks fail as they should on a changed snippet, an extra import, `sorry`, a private declaration, a warning, and a native axiom in a named theorem. The CI step simply calls the script.
- **Page.** `exact?` finds Fermat's rule as claimed, dot notation works for `Convex.prox_convexIndicator_mem`, and both website links respond.

## Not checked
- The installation steps in a fresh project, the 14-minute build time, and any project with its own Mathlib.
- A real CI run, the full vacuity scan, `con-leche`, and the website build.
- The citation of [NW, Theorem 12.6] against the book.
- Open Mathlib PRs, apart from #39168, which is still open.

The repository is unchanged. I deleted the build copy I used for the script tests.
