**Overall verdict on mathematical correctness:** **No mathematical error was found.**

I independently recomputed and verified every mathematical claim in the new subsection [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L758-L862) and compared it against [SimplicialSubdivision.lean](ConvexAnalysis/SimplicialSubdivision.lean#L879-L1463):

- **Counterexample ($\mathbb{R}^3$):** $D = [1,10]\times[0,3/2]\times[0,10]$ is a nonempty bounded polytope in $\mathbb{R}^3_+$; $u^1=(2,1,1), u^2=(0,1,1), u^3=(1,2,1), u^4=(1,1,2) \in \mathbb{R}^3_+$ are affinely independent ($\det[u^2-u^1, u^3-u^1, u^4-u^1] = -2 \ne 0$). On $M$, $g_1(x)=x_1-1$ takes values $1,-1,0,0$, so $s=1$, $z=2$, $\rho(M)=3$. On $[u^1,u^2]$, $v=(1,1,1) = \tfrac12 u^1 + \tfrac12 u^2$ has $g_1(v)=0$. On $M_1=[v,u^2,u^3,u^4]$ and $M_2=[u^1,v,u^3,u^4]$, $g_1$ takes values $0,-1,0,0$ and $1,0,0,0$ (both trivial), while $g_2(x)=3/2-x_2$ takes $1/2,1/2,-1/2,1/2$ on both, so both children are nontrivial with $s_1=s_2=2$, $z_1=z_2=0$, and $\rho(M_1)=\rho(M_2)=2 < 3=\rho(M)$.
- **Proof gap and $r \ge 4$:** When $s_\nu > s$, $\rho(M_\nu)-\rho(M)=(s_\nu-s)+(z_\nu-z)<0$ requires $z - z_\nu > s_\nu - s \ge 1$, hence $z \ge 2$. Since $g_s$ takes opposite signs at two distinct vertices, $z \le r-2$, so a strict decrease requires $r \ge 4$ (and $n \ge 3$ for an affinely independent simplex). For $r=3$ (triangles), $z \le 1$, so $\rho$ cannot decrease, though equality $\rho(M_\nu)=\rho(M)$ occurs.
- **Corollary $N \le (r-1)m$:** Trivial for $N=0$; for $N\ge 1$, $M_0,\dots,M_{N-1}$ are nontrivial ($r\ge 2, m\ge 1$), and $(r-1)(s-1)+z \in \{0,\dots,(r-1)m-1\}$ increases strictly at each step (by $(r-1) - z \ge 1$ when $s < s'$, and by $z' - z \ge 1$ when $s = s'$), yielding $N \le (r-1)m$.
- **8-step chain in $\mathbb{R}^2$:** Every step from $M_0 = T(1,1)$ to $M_8 = T(1/16, 1/16)$ is a valid $D$-bisection: for $k=0,1,2,3$, $T(2^{-k}, 2^{-k})$ has $s=k+1, z=0$ ($\rho=k+1$) and replaces $(2^{-k},0)$ by $(2^{-k-1},0)$; $T(2^{-k-1}, 2^{-k})$ has $s=k+1, z=1$ ($\rho=k+2$) and replaces $(0,2^{-k})$ by $(0,2^{-k-1})$; $M_8 = T(1/16,1/16)$ has $g_i \ge 0$ at all vertices and is trivial. On $M_0,\dots,M_7$, $\rho$ takes values $1,2,2,3,3,4,4,5$.
- **Conical form (Proposition VII.15):** With $h_i(x,t)=\sum_j a_{ij}x_j - b_i t$, $h_i(u,1)=g_i(u)$ holds identically, $y^j=(u^j,1)\in\mathbb{R}^4_+$ are linearly independent, $(v,1)=\tfrac12(y^1+y^2)$, and all signs, zeros, and $\rho$-values match ($3 \to 2$).
- **Lean names and commit:** All `\lean{...}` declarations cited in the note exist in `ConvexAnalysis/` under the stated namespaces at commit `2f88030` (full hash `2f880309b9616e63a4066b73d485800b427dcd85`, Lean `v4.37.0-rc2`, Mathlib `07be4be`). The statements of `Simplicial.IsDBisection.lt_or_eq_and_lt`, `Simplicial.length_le_of_isDBisection`, and `Simplicial.exists_finset_isTrivial` match the note's Theorem 4.2, Corollary 4.3, and accompanying prose; minor mismatches in how `exists_htPotential_lt` and `exists_dBisection_chain` are described are listed below.

---

### Findings

1. **Location:** Section 5 (`sec:context`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1153)  
   **Severity:** inconsistency  
   **What is wrong:** The sentence reads `"This is our criterion for not counting it among the ten items"`, left over from version 2. Version 3 has eleven items.  
   **Concrete fix:** Change `"ten items"` to `"eleven items"`.

2. **Location:** Bibliography entry `ConvexAnalysisLean`, [references.bib](notes/textbook-corrections/references.bib#L458-L465) (line 462)  
   **Severity:** inconsistency  
   **What is wrong:** The `note` field still cites `Commit \texttt{d8dec6f}` (the version-2 commit, which predates `ConvexAnalysis/SimplicialSubdivision.lean`), whereas Appendix A ([schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1418)) cites `2f88030`.  
   **Concrete fix:** Replace `Commit \texttt{d8dec6f}` with `Commit \texttt{2f88030}` on line 462 of `references.bib`.

3. **Location:** Section 4.2 (`sec:ht711`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L812-L814), and Appendix A (`app:lean`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1481-L1482)  
   **Severity:** inconsistency  
   **What is wrong:** Lines 812–813 state that `\lean{Simplicial.exists_htPotential_lt}` `"states affine independence, u^j >= 0, the test indices, the D-bisection and the values of \rho"`. In [SimplicialSubdivision.lean](ConvexAnalysis/SimplicialSubdivision.lean#L1270-L1276), the theorem's type asserts only the strict inequalities `htPotential g (update U p v) 1 < htPotential g U 0` and `htPotential g (update U q v) 1 < htPotential g U 0`, not the numerical values `3` and `2` (which appear only inside the proof). Likewise, `\lean{Simplicial.exists_dBisection_chain}` ([SimplicialSubdivision.lean](ConvexAnalysis/SimplicialSubdivision.lean#L1420-L1422)) asserts only `∃ g U, ∀ j < 8, IsDBisection g (U j) (U (j + 1))`; the values $1,2,2,3,3,4,4,5$ of $\rho$ along the chain and the triviality of the final triangle are not in its type, but are omitted from the `"On paper only"` summary in Appendix A (lines 1481–1482).  
   **Concrete fix:** On lines 812–813, replace `"and the values of $\rho$"` with `"and $\rho(M_1), \rho(M_2) < \rho(M)$"`. In Appendix A (lines 1481–1482), add `"the values of $\rho$ along the chain and the triviality of its last triangle"` (or note that the exact $\rho$-values in Section 4.2 are on paper / inside the proofs).

4. **Location:** Section 1 (`sec:intro`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L125)  
   **Severity:** inconsistency  
   **What is wrong:** `(Sections~\ref{sec:bc619}, \ref{sec:nw61}, \ref{sec:neumaier}, \ref{sec:ht711})` lists `sec:neumaier` (Section 4.4) before `sec:ht711` (Section 4.2), rendering out of numerical order as `"(Sections 2.2, 3.2, 4.4, 4.2)"`.  
   **Concrete fix:** Reorder to `(Sections~\ref{sec:bc619}, \ref{sec:nw61}, \ref{sec:ht711}, \ref{sec:neumaier})`.

5. **Location:** Section 1 (`sec:intro`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L135), and Section 7 (`sec:discussion`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1377)  
   **Severity:** inconsistency / wording  
   **What is wrong:** Line 135 writes `"from the proof or another chapter (Horst--Tuy)"`, which became ambiguous now that there are two Horst–Tuy items (line 141 explicitly cites `Proposition~VII.11 of \cite{HT}`). Similarly, line 1377 writes `"the concavity on $\R^n$ that Horst and Tuy's proof uses"` without naming Theorem I.1 (whereas line 1384 names `Proposition~VII.11 of \cite{HT}`).  
   **Concrete fix:** Change `(Horst--Tuy)` on line 135 to `(Theorem~I.1 of \cite{HT})`, and on line 1377 write `"the concavity on $\R^n$ that the proof of Theorem~I.1 of \cite{HT} uses"`.

6. **Location:** Section 4.2 (`sec:ht711`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L800-L802)  
   **Severity:** overclaim / wording  
   **What is wrong:** `"This needs $z\ge2$, hence $r\ge4$: for triangles $\rho$ cannot drop, though it can stay equal (see the chain below), and the counterexample is in the smallest dimension."` Without qualification, `"the counterexample is in the smallest dimension"` conflates a counterexample to Proposition VII.11 ($\rho(M_\nu) > \rho(M)$) with a strict decrease ($\rho(M_\nu) < \rho(M)$). Equality $\rho(M_\nu) = \rho(M)$ already refutes Proposition VII.11 in $\mathbb{R}^2$ ($r=3$), even with both children nontrivial (e.g., $u^1=(2,1), u^2=(0,1), u^3=(1,2)$ with $g_1(x)=x_1-1$, $g_2(x)=3/2-x_2$). Moreover, passing from $r \ge 4$ to $n \ge 3$ uses $r \le n+1$ (affine independence).  
   **Concrete fix:** Revise the ending to `"and, for an affinely independent simplex ($r\le n+1$), $\R^3$ is the smallest dimension in which $\rho$ can decrease (equality already refutes $\rho(M_\nu) > \rho(M)$ in $\R^2$)."`.

7. **Location:** Section 4.2 (`sec:ht711`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L834-L835)  
   **Severity:** overclaim / wording  
   **What is wrong:** `"The bound $(r-1)m$ is attained, and it exceeds the $m + r$ of the book's remark."` Stated unconditionally, $(r-1)m > m + r$ is false when $(r-2)m \le r$ (e.g., for $r=2$, or $r=3$ and $m \le 3$).  
   **Concrete fix:** Change `"and it exceeds"` to `"and it can exceed"` (or `"and exceeds the $m + r$ of the book's remark whenever $(r-2)m > r$"`).

8. **Location:** Section 4.2 (`sec:ht711`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L854-L859)  
   **Severity:** wording  
   **What is wrong:** Line 854 introduces Section VII.3.4 as `"for an unbounded $D$"` and lines 857–858 say `"It fails for the cone over the counterexample, generated by $y^j = (u^j,1)$ and split at $(v,1)$"`. In the counterexample of lines 804–806, $D = [1,10]\times[0,3/2]\times[0,10]$ is bounded (because of $g_3, g_4$). If Section VII.3.4 targets genuinely unbounded $D$, dropping $g_3, g_4$ makes $D = [1,\infty)\times[0,3/2]\times[0,\infty)$ unbounded without changing any sign, zero, or $\rho$-value.  
   **Concrete fix:** Either write `"for a possibly unbounded $D$"` (if that matches Horst–Tuy), or add `"(dropping $g_3$ and $g_4$ makes $D$ unbounded without changing the signs or zeros)"`.

9. **Location:** Section 7 (`sec:discussion`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L1397-L1399)  
   **Severity:** wording  
   **What is wrong:** In the semicolon-separated list of lessons, `"and"` sits before the penultimate clause (`"; and when a proof replaces an object ... speaks of the original; in an argument by a potential, check every case."`), left over from version 2 before the final clause was appended.  
   **Concrete fix:** Move `"and"` before the final clause: `"...parameter range; when a proof replaces an object by a larger one to meet a theorem's hypotheses, check that the conclusion still speaks of the original; and in an argument by a potential, check every case."`

10. **Location:** Section 4.2 (`sec:ht711`), [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L761-L789) and [schilly-textbook-corrections.tex](notes/textbook-corrections/schilly-textbook-corrections.tex#L846-L861)  
    **Severity:** unverified (cannot be checked without the book and cited papers)  
    **What is unverified:** Without access to Horst–Tuy (3rd ed., 1996) and the cited sources, this referee marks the following claims as **unverified**:
    - All verbatim quotations, equation numbers (27), (28), (30), (31), and page numbers (pp. 354–355) for Proposition VII.11, its proof, the `"Noting that \rho(M) \le m+r"` remark, Corollaries VII.6–VII.7, and the misprint `"(21)"` for `"(28)"` on p. 354.
    - That Proposition VII.12's proof cites Corollary VII.6 (line 853).
    - The verbatim quotation, page number (p. 363), `"without proof"` status, and notation of Proposition VII.15 in Section VII.3.4, and what `"the two consequences the book draws from it"` are (lines 854–860).
    - The quotation `"a modified presentation of Tuy and Horst (1988)"`, the attributions to Ban (1983, 1986) and Tam and Ban (1985), and the absence of errata or citations to Propositions VII.11 and VII.15 in later literature (lines 846–850). (The note is appropriately candid here in stating that only the abstract of `TuyHorst1988` was read, that Ban / Tam–Ban were not obtained, and that `"not found"` means `"as far as we could find"`.)  
    **Concrete fix:** No text change required if already verified against page images as stated in Appendix B; for lines 859–860, naming the two consequences of Proposition VII.15 (by number, if numbered in the book) would make the claim self-contained for a reader without the book.
