# A single run count detects slow denominator growth

Suppose $a<b$ are two fixed points of Minkowski's question-mark function in $(0,1/2)$. Some fixed point $x\in[a,b]$ then satisfies

$$
210N\ \le\ 553T_x(N)+C\quad\text{for every }N
$$

for a constant $C$. For each of the first $N$ starting positions in the binary expansion of $x$, add one if the next three bits are equal and another one if the next four bits are equal. The resulting total is $T_x(N)$. In particular its limiting lower frequency is at least $210/553$, about $0.37975$. Independent fair bits have mean $3/8$ for this statistic. [Obstruction and conjecture implications](EqualRunAudit.lean) · [Identification with ordinary binary digits](EqualRunDigits.lean)

The continuant argument gives the stronger eventual threshold $21/50$. The finite-window argument below gives the explicit additive constant $896(14+c)+4522$ at all depths when the area is bounded by $2^{n+c}$. [Continuant proof](ContinuantRunCriterion.md)

The five-fixed-point conjecture follows if every fixed point $x$ in $(5/12,3/7)$ has $210N-553T_x(N)$ unbounded above. Convergence of $T_x(N)/N$ to $3/8$ at each such point is sufficient. The unboundedness for actual fixed points is open.

## Why constant runs matter

Take a 14-bit word with integer code $j$. Its Farey matrix has determinant one, and applying it increases the product of the two denominators by a factor of at least $g_j=1+4b_jc_j$. Write $t_j$ for the number of constant initial windows of widths three and four. The archive supplies an integer $h(u)$ between 0 and 4,522 for each 13-bit word. For each of the 16,384 possible windows Lean verifies

$$
1106-553t_j+h(\lfloor j/2\rfloor)
\ \le\ \lfloor\log_2(g_j^{64})\rfloor+h(j\bmod8192).
$$

When the window moves one place the two $h$ terms telescope. The sum of the gains is bounded above by the change in fourteen consecutive logarithms of denominator products. Two lower fixed points force an intermediate fixed point whose denominator product is at most $2^{n+c}$ at depth $n$. These fourteen terms allow a slope of $14\cdot64=896$. Subtracting this from 1,106 gives the coefficient 210. [Kernel-checked table](PackedRunTable.lean) · [Telescoping proof](EqualRunGrowth.lean) · [Bounded-growth witness](EqualRunFixed.lean)

## Finite observation

The first 2,286,455,625 shared bits give 2,286,455,622 starts and $T=857,411,931$. Every fixed point in the lower half therefore has $210N-553T=6,006,882,777$ at this prefix. The last start count in this finite prefix with $210N-553T\le0$ was 13,048. The table and the digit-prefix calculation use independent integer programs. [Potential](equal-runs-14.json) · [Counts](equal-run-prefix.tsv) · [Verifier](verify_equal_runs.py)

