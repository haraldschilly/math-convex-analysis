<!-- description: A linear program with two variables, certified optimal by dual prices, with its optimal value as a function of the supplies. -->

**The problem.**

$$\max \; 30 x_0 + 60 x_1 \quad \text{subject to} \quad
2 x_0 + 3 x_1 \le 36, \quad x_0 + 3 x_1 \le 24, \quad x_1 \le 8, \quad x \ge 0.$$

**The theorem that does the work** is `lp_le_isMaxOn_and_isMinOn_of_eq`: if $x \ge 0$, $A x \le b$, $y \ge 0$,
$y^{T} A \ge c^{T}$ and $c^{T} x = b^{T} y$, then $x$ solves the program and $y$ solves its dual. Here
$x = (12, 4)$, $y = (10, 10, 0)$ and both values are $600$.

**Try.** In Sections 1 to 3, change the data $A$, $b$, $c$ together with the plan and the prices: the proofs compute
the checks, and fail if the prices are no certificate. The later sections, on the standard form and the value
function, need data of their own.
