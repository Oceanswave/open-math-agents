# An optimal continuant inequality for the five-fixed-point problem

If two lower fixed points of Minkowski's question-mark function exist, some fixed point $x$ between them satisfies, for every $N$,
$$
T_x(N) \ \ge\ \theta N-C,\qquad
\theta=2-\frac{3\log 2}{\log(2+\sqrt3)}=0.4210265593\ldots .
$$
Here $T_x(N)$ counts all-equal triples and all-equal quadruples starting at the first $N$ binary positions. Lean proves $421/1000<\theta\le8/19$. Consequently the five-fixed-point claim follows if $\theta N-T_x(N)$ is unbounded above for every fixed point in $(5/12,3/7)$. The unbounded condition for actual fixed points remains open. [Fixed-point inequality](SharpRunFrequency.lean) · [Criterion and rational bounds](SharpContinuantAudit.lean)

## Exact growth rate

Give a run of length 1 weight 2, a run of length 2 weight 4, and every longer run weight 5. Write $W$ for total weight. The larger Farey denominator after any such word is at least $\rho^W$, where $\rho=(2+\sqrt3)^{1/6}$. This base is optimal even if any fixed multiplicative constant is allowed in the denominator estimate. [Universal lower bound and sharpness](OptimalContinuantRate.lean)

The proof uses the function
$$
H(Q,P)=\min(Q+tP,\ uQ+vP),\qquad
t=(\sqrt3-1)/2,\quad u=(1+t)/\rho^2,\quad v=1/\rho^2 .
$$
The update $(Q,P)\mapsto(rQ+P,Q)$ increases $H$ by at least $\rho^{w(r)}$. The two linear forms give exact equalities for the alternating pair of run lengths 1 and 2. For the other cases rational enclosures certify the inequalities. The two-run matrix has trace 4, determinant 1 and largest eigenvalue $2+\sqrt3$. Repeating the pair $k$ times gives weight $6k$ and denominator at most $2(2+\sqrt3)^k$. [Algebraic parameters](ExactContinuantParameters.lean) · [One-run inequalities](SharpContinuantGrowth.lean)

For a prefix of length $n$, its weight plus the number of all-equal triples and quadruples fully inside it equals $2n$. If its largest denominator satisfies $Q^2\le K2^n$ at every depth, taking logarithms of the lower bound gives the stated linear inequality with an additive constant. The previous proof identifies the same count exactly with a sum of continued-fraction coefficients at run boundaries. [Continued-fraction identity](ContinuantRunCriterion.md)

## How closely a periodic word approaches the threshold

Take one million pairs of successive run lengths 1 and 2 followed by a run of length 800,042. Repeat this list, alternating binary symbols at each run boundary. Each complete list uses **3,800,042 bits** and contains **1,600,079** all-equal triples and quadruples, a ratio of **0.4210687671**. The Farey denominator squared is at most $2^n$ at every complete block boundary. At intermediate prefixes it is at most $2^{3800042}2^n$. Thus the denominator-growth condition alone permits this nearby frequency. The example is a periodic digit sequence. [Block bounds](PeriodicContinuantExample.lean) · [All prefix bounds](RunPeriodPrefixes.lean)

An independent integer calculation raises the two-run matrix to the millionth power, appends the long run, and checks the denominator inequality directly. It also verifies the rational parameter enclosures and the cone inequalities. [Integer verifier](verify_sharp_continuant.py)

