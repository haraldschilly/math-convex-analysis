# M20-D. Closedness criteria and existence of minimizers

Sources: [R, Theorems 9.1, 9.2, 9.3, 9.8, 20.3, 27.3 and their corollaries]. Rules: `research/m19/common-brief.md`, `AGENTS.md`. Depends on B
for the polyhedral cases. Existing API: `Recession.lean`, in particular `Convex.isBounded_iff_recessionCone_subset` and
`ConvexFun.exists_isMinOn_of_recessionFunction_nonpos_imp`. Read these first; some corollaries may be one step away.

Suggested file: `Closedness.lean`; a second one for functions if it grows beyond about 700 lines.

1. **Images of closed convex sets** [R, Theorem 9.1], finite dimension: if every recession direction of `C` in the kernel of `A` is a lineality
   direction, `A '' C` is closed and its recession cone is the image. First the case without such directions (preimages of bounded sets are bounded),
   then divide by the common lineality space. PaperLib (`LinearImageClosure`) has the first case.
2. **Sums** [R, Corollaries 9.1.1, 9.1.2]: `C + D` is closed if opposite recession directions are lineality directions; strong separation of `C` and `D`
   as a consequence.
3. **Functions** [R, Theorem 9.2, Corollaries 9.2.1, 9.2.2]: partial infima and infimal convolutions are lower semicontinuous and attained; the
   recession function of the result. State the condition with `recessionFunction` as in the library.
4. **A polyhedral and a closed set** [R, Theorem 20.3, Corollary 20.3.1]: divide by the lineality space of the closed set; the image of the
   polyhedron is a polyhedron by B; apply 2.
5. **Existence** [R, Theorem 27.3]: a lower semicontinuous convex `f` attains its infimum over a closed convex set without common recession directions,
   and over a polyhedron if `f` is constant in the common ones. The second part by division by the directions in which `f` is constant.
   Corollary 27.3.1 contains `IsPolyhedralFun.exists_isMinOn_quadratic_add`; replace that proof only if the result is shorter.

**Witnesses:** a sum of two closed convex sets that is not closed (`{x > 0, x y ≥ 1}` and a line) for the necessity of the condition; a half-plane and a
closed disc, and a half-plane with a parallel strip, for item 4; `exp` on `[0, ∞)` and on `ℝ` for item 5.

**Left out:** [R, Theorems 9.4–9.7] unless a proof needs them, [R, Corollary 27.3.3] with infinitely many constraints, Helly's theorem.
