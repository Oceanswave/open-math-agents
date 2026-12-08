# Rational approximation at the extremal lower fixed points

Let $F$ be Minkowski’s question-mark function on the unit interval. Take a reduced rational $r=p/q$ strictly between 5/12 and 3/7. Write $L=\lfloor\log_2 q\rfloor$, and let $D$ be the least nonnegative integer with $q\leq \mathrm{Fib}_{D+2}$, where the Fibonacci sequence starts with 0 and 1. Set

$$
m=\max(0,2(L+1)-D),\qquad T=m+2(\lfloor\log_2(m+4)\rfloor+1)+4.
$$

* If $x$ is the smallest or largest fixed point in [5/12, 3/7], then $(T+4)q^2|x-r|\geq1$.
* If $(T+2)q^2|F$r$-r|<1$, then $F$ has at least nine distinct fixed points on [0,1].
* For $L\geq6$, the Lean proof gives $5m\leq3L+9$.

At the Stern–Brocot level $N$ where $r$ first appears, Fibonacci growth gives $D\leq N$. The choice of $T$ ensures $q^2(T+1)(T+2)\leq 2^{N+T}$. Put $U=2^{-N-T}$. If a fixed point $x$ violates the first bound, the two rational fans about $r$ force $F(x-2U)>x-2U$ and $F(x+2U)<x+2U$. The signs at 5/12 and 3/7 give a further fixed point on each side. For the second result the same budget bounds the signed displacement on the appropriate fan and produces a reversed adjacent edge. Symmetry then gives the nine-point conclusion.

The broader logarithmic approximation of the extremal fixed points was proved by Gayfulin and Shulga. The formulas here give explicitly computable constants and a separate sufficient test for a counterexample. Uniqueness among fixed points satisfying the first bound remains open. [Gayfulin and Shulga, Theorem 3](https://arxiv.org/abs/1811.10139)

The independent integer replay checks the allowance for every denominator through 65,536 and computes the counterexample test at all 8,191 interior seed vertices through row 18. Its smallest scaled displacement is 171/32 at 8/19. [Replay](verify_extremal_fibonacci.py)

[Extremal theorem](ExtremalFibonacciSeparation.lean) · [Rational test](FibonacciFanBudget.lean) · [Project reduction](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.lean) · [Project proof](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H2.lean) · [Proof verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H2-verdict.json)

