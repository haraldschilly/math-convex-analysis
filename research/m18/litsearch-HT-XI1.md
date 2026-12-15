# Literature search: HT Proposition XI.1 (one-step optimality of Piyavskii) and the endpoint condition

## Summary
- The gap is known in the literature, in the one source that actually treats one-step optimality for Lipschitz
  maximization: Sukharev's book, Section 4.2 of Chapter 4. He says that the one-step optimal algorithm coincides with
  the polygonal (saw-tooth) method only "starting from the third step". For the case where the saw-tooth peak is an
  endpoint he gives a different, one-step optimal rule: 1-(1-alpha)/3, not the endpoint.
- I found no erratum for Horst-Tuy and no later paper that points out the HT error.
- The HT statement of Proposition XI.1 is unconditional, and HT's Algorithm XI.3 starts at the midpoint, so HT's setup
  does not avoid the problem.

## 1. Horst-Tuy, 3rd ed. (checked locally, pdftotext)
R. Horst, H. Tuy, Global Optimization: Deterministic Approaches, 3rd rev. and enlarged ed., Springer, Berlin, 1996.
DOI 10.1007/978-3-662-03199-5. Certain.

- Ch. XI Sec. 1.2 (printed pp. 611-616).
- Algorithm XI.3 starts with x^1 = (a+b)/2 and F_1 = f(x^1) - L|x - x^1|. It sets x^{k+1} in argmin F_k([a,b]).
  It does not evaluate the endpoints first.
- The text says "Obviously, the second and the third evaluation points in Piyavskii's algorithm are a and b, where
  x^2 = a implies x^3 = b and x^2 = b implies x^3 = a."
  So the endpoints do get evaluated, but by the algorithm itself, as steps 2 and 3, and not as a preprocessing step.
- It then defines "optimality in one step" (cf. Sukharev (1985) for a related definition). The error is
  Delta_k(phi) = phi*-based (17), and the worst case over Phi_{k-1}(f) is the quantity (18).
- "Proposition XI.1. Piyavskii's algorithm is optimal in one step in the sense of (17), (18)." No hypothesis such as
  "k >= 4" or "both endpoints evaluated" is stated.
- Proof idea. Let a_{k-1}, b_{k-1} be the nearest evaluated points left and right of the peak x_{P,k}. If the next point
  x^k lies outside [a_{k-1}, b_{k-1}], the worst-case error does not improve. If it lies inside, the best choice is the
  peak. The proof implicitly assumes that both a_{k-1} and b_{k-1} exist and are evaluated points, that is, the peak is
  an interior tooth. At k=3 with x^1 = 1/2, x^2 = 0 the peak t=1 is a boundary tooth, so the proof does not apply.
  This confirms the formalization's diagnosis.
- Surrounding text (p. 611-612) credits Piyavskii 1967/72, Shubert 1972, Timonov 1977, and cites Hansen et al.
  (1989, 1991) and Hansen-Jaumard (1995). The one-step optimality definition refers to Sukharev (1985).
- The 2nd edition preface (May 1992) says only that "some errors and misprints in the first edition are also
  corrected". I did not find which ones.
- Not checked: the 1st (1990) and 2nd (1993) editions' text of Prop. XI.1, and any errata sheet. Web search found no
  errata list for the book (Springer pages only show the bibliographic data). So I cannot say whether the 1st/2nd
  editions state it the same way. The "(1996)" 3rd-edition numbering suggests that Ch. XI.1 was extended later
  (Hansen-Jaumard 1995 is cited), but this is a guess.

## 2. Sukharev, Minimax Models in the Theory of Numerical Methods (checked locally)
A. G. Sukharev, Minimax Models in the Theory of Numerical Methods, Theory and Decision Library 21, Kluwer, Dordrecht,
1992. Certain about the data; the text below is read from the local copy.

- Ch. 1 Sec. 4.14 (pp. 33-35). Defines "one-step optimal" via (4.21), (4.22): the algorithm minimizes, at each
  realizable situation z^i, the worst-case error of the next step. It warns that one-step optimal algorithms need not
  be good globally. It cites Gross-Johnson, Chernous'ko 1970b, Strongin 1978, Saltenis 1971 and Zilinskas 1975 for
  optimization.
- Ch. 4 Sec. 4.2 (pp. 172-173), "One-step optimal algorithm for the class of one-variable functions satisfying the
  Lipschitz condition" (K=[0,1], rho = M|u-v|):
  - x_1 = 1/2 (4.9), then x_{i+1} by (4.8), (4.10).
  - If the maximum of phi_{2i}(x) = min_j {y_j + M|x - x_j|} is attained in the interior (not at 0 or 1), x_{i+1} is
    that argmax (the Piyavskii point). If it is attained at 0, then x_{i+1} = beta_1/3. If it is attained at 1, then
    x_{i+1} = 1 - (1 - alpha_{i+1})/3. That is, the one-step optimal point is NOT the endpoint but one third of the
    way into the end gap.
  - Quote: "This makes it clear that, starting from the third step, the one-step optimal algorithm (4.8)-(4.10)
    coincides with the algorithm x_{i+1} = argmax phi_{2i}(x) [polygonal method] which is sometimes called polygonal
    method and has been discussed in many papers, see Danilin [71], Danilin and Piyavskii [67], Lbov and Grunov [76],
    Piyavskii [67, 72], Shubert [72a, b], Timonov [77], and Vasil'ev [80]."
  - Note: the quote is taken from garbled OCR (the "starting from the third step" and the "polygonal method" parts
    are legible).
- Check against the counterexample (my own computation, with error = f_best - min of new cover, worst case over the
  admissible value at the new point). With evaluated points x^1 = 1/2 (f=0), x^2 = 0 (f=1/2), L=1, and a new point
  t = 1/2 + s with end gap g = 1/2 - s, the worst-case error is max(s/2, 1/2 - s). It is minimized at s = 1/3,
  t = 5/6, error 1/6. This is exactly Sukharev's 1 - (1-alpha)/3 with alpha = 1/2. Evaluating at t = 1 gives 1/4, and
  t = 7/8 gives 3/16, so the 7/8 of the formalization is better than the endpoint but not optimal itself. 5/6 is the
  true one-step optimum (error 1/6). The claim "7/8 leaves at most 3/16" is correct as an upper bound; 5/6 / 1/6 is
  the sharper value, which may be worth a docstring remark. This relies on my reading of the error convention (the
  formalization's convention gives 1/4 at t=1, which I reproduced).
- His one-step optimal algorithm needs no endpoint preprocessing: start x_1 = 1/2, and from the third step on it
  agrees with the saw-tooth rule. This also matches the note that the algorithm "from the 4th point on" is fine.
  (The task statement says "fourth point"; Sukharev says "third step" meaning that the rule x_{i+1} = argmax holds
  from the third step on in his indexing, where the inequality of ends is handled in the first two steps. Possible
  index mismatch with the formalization: his x_1 = 1/2 and the end-gap rule applies for i=1, 2 only if the peak is at
  an end. I did not resolve this precisely.)
- Caveat: the statement is read from a partially garbled OCR text.

## 3. Sukharev's papers 1971, 1972, 1985 (local PDFs)
- A. G. Sukharev, "Optimal strategies of the search for an extremum", USSR Comput. Math. Math. Phys. 11(4) (1971)
  119-137 (Zh. Vychisl. Mat. Mat. Fiz. 11(4), 910-924). Passive strategies only. No one-step discussion.
- A. G. Sukharev, "Best sequential search strategies for finding an extremum", USSR Comput. Math. Math. Phys. 12(1)
  (1972) 35-50 (Zh. Vychisl. Mat. Mat. Fiz. 12(1), 35-50). Defines optimal v-step strategies and "best" strategies
  that use the information of all earlier steps (sequentially optimal). It does not discuss Piyavskii's rule or
  one-step optimality in the HT sense (grep found no "one-step", only a Piyavskii reference in the bibliography).
  The exact page ranges and volume numbers are from the local header and memory; they should be rechecked.
- A. G. Sukharev (1985), "The equality of errors in classes of passive and sequential algorithms" (local PDF; I
  only checked that it has no one-step statement). This is the paper HT cite for the definition. Full data to be
  taken from the PDF.
- The Sukharev data in the HT bibliography were not checked.

## 4. Other sources (web only, abstracts)
- P. Hansen, B. Jaumard, S.-H. Lu, "On the number of iterations of Piyavskii's global optimization algorithm",
  Math. Oper. Res. 16(2) (1991) 334-350, DOI 10.1287/moor.16.2.334. Abstract: n_P <= 2 n_B + 1, sharp. Compares with
  the best possible algorithm. Full text not read; I do not know how it initializes or whether it discusses
  one-step optimality. Probably it uses the endpoints or an initial interval; unchecked.
- Hansen, Jaumard, Lu, "Global optimization of univariate Lipschitz functions: I. Survey and properties" and "II. New
  algorithms and computational comparison", Math. Programming 55 (1992) 251-272 and 273-292, DOIs
  10.1007/BF01581202 and 10.1007/BF01581203. Not read.
- P. Hansen, B. Jaumard, "Lipschitz Optimization", in Handbook of Global Optimization (R. Horst, P. M. Pardalos,
  eds.), Kluwer, 1995, pp. 407-493, DOI 10.1007/978-1-4615-2025-2_9. Not read (TOC has Sec. 2.1.4 Piyavskii's
  algorithm, 2.1.5 convergence). This is the likeliest place for an endpoint remark or a statement that Piyavskii
  initializes at both endpoints.
- Bouttier, Cesari, Ducoffe, Gerchinovitz, "Regret analysis of the Piyavskii-Shubert algorithm for global Lipschitz
  optimization", arXiv:2002.02390. Text checked: no one-step or endpoint discussion; it only cites HJL.
- Not found/not reached: Zhigljavsky-Zilinskas (Stochastic Global Optimization / Global Optimization Theory and
  Methods), Pinter (Global Optimization in Action), Sergeyev-Strongin-Kvasov, Danilin, Zilinskas 1975, Strongin
  1978. I could not check them. Web search did not return anything on endpoint conditions. A Springer chapter
  ("On effectiveness measures for optimal search methods", 10.1007/BFb0006775) said to mention "optimal one-step
  methods for the global maximum of Lipschitz functions" was not fetchable (paywall/redirect); authors unknown.

## Conclusion
- The endpoint gap is known in substance to the one-step-optimality literature (Sukharev 1992, Sec. 4.2): with an
  unevaluated end gap, one-step optimal differs from the saw-tooth peak (1/3 rule), and the polygonal method is
  one-step optimal only from the third step on. I read this from the book; the original Sukharev paper that Sukharev's
  Sec. 4.2 builds on (his Chapter 4, [81c]-type references) was not located.
- HT Prop. XI.1 as stated is wrong at the third point for a boundary tooth. No erratum and no explicit later
  criticism found. So the HT-specific observation (the unconditional statement) appears new as far as I could
  check, but I could not read Hansen-Jaumard 1995 or the HJL papers, and could not check the 1st/2nd editions.
- Suggested wording for the docstring: "Sukharev [Minimax Models, Sec. 4.2] states that the saw-tooth rule is
  one-step optimal from the third step on, and gives the one-third rule for an unevaluated end gap; HT
  Proposition XI.1 omits this condition."
