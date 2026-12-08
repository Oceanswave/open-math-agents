# Testing the five-fixed-point conjecture with a single run count

Suppose that Minkowski’s question-mark function has two fixed points in the lower half of the unit interval. Then there is a fixed point $x$ between them for which, at **every sufficiently large** $N$,

$$
T_x(N)>\frac{21}{50}N.
$$

At each of the first $N$ starts in the binary expansion of $x$, count one if the next three bits are equal and one more if the next four are equal. Their sum is $T_x(N)$. The expected count under independent fair bits is $3N/8$. During the first **2,286,455,622** observed starts common to every lower fixed point, the highest ratio was **1,482/3,760**, about 0.39415. It first occurred at start count 3,760. [Fixed-point obstruction](BinaryRunObstruction.lean) · [Full-prefix statistics](continuant-run-prefix.tsv)

Consequently, the original five-fixed-point conjecture follows if every fixed point in $(5/12,3/7)$ has arbitrarily large $N$ for which $50T_x(N)\le21N$. This unbounded assertion is open.

## An equivalent count from the partial quotients

For a fixed point in the seed interval, write $x=[0;a_1,a_2,\ldots]$, put $S_m=\sum_{j=1}^m a_j$, and write $u_+=\max(u,0)$. For every $m\ge1$,

$$
T_x(S_m-1)=\sum_{j=1}^m\big((a_j-2)_++(a_j-3)_+\big).
$$

This gives a sufficient test using only the continued-fraction coefficients. It suffices that at each seed fixed point the displayed sum be at most $21(S_m-1)/50$ for arbitrarily large $m$. To see the identity, prepend a zero to the binary expansion, which represents $x/2$. The question-mark functional equation makes its successive run lengths $a_1,a_2,\ldots$. The extra starting position contributes zero since $x/2$ starts with 001. [Gauss-map proof](GaussEqualRunSum.lean) · [Coefficient criterion](ContinuedRunCriterion.lean)

## Denominator estimate

A binary run of length $r$ takes the ordered Farey denominators $(Q,P)$ to $(rQ+P,Q)$. Give runs of lengths 1, 2 and at least 3 the weights 2, 4 and 5. In a word of length $n$ their total weight plus the number of all-equal triples and quadruples contained in that word is exactly $2n$. [Integer word proof](RunWordCounting.lean)

Put $\rho=6227/5000$ and $H(Q,P)=\min(1000000 Q+366025 P,\ 880663 Q+644690 P)$. For each run, $H(rQ+P,Q)\ge\rho^{w(r)}H(Q,P)$. Checking the linear inequalities for runs of length 1, 2 and 3 suffices by monotonicity. Thus the larger final denominator is at least $\rho^{\sum w}$. Between two lower fixed points there is a fixed point for which every prefix has $Q^2\le K2^n$ for a fixed $K$. If repeats occupied at most $21n/50$, the total weight would be at least $79n/50$. Since $\rho^{158}>2^{50}$, that can occur at only finitely many lengths. [Continuant estimate](RunContinuantGrowth.lean) · [Eventual strict inequality](RunContinuantObstruction.lean)

The independent verifier checks the linear inequalities at their breakpoints, enumerates every binary word through length 12, and checks the recorded maximum. With the shared digit file, it verifies its SHA-256 and rescans all starts. [Verifier](verify_continuant_frequency.py) · [Lean audit](ContinuantFrequencyAudit.lean)

