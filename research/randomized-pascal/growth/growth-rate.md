# The exponential growth rate of randomized Pascal rows

Start with a single 1. Zero-extend each row, and draw an independent coin for each child with parents $a,b$. The child equals $a+b$ with probability $p$ and $|a-b|$ otherwise. Write $U_{n,s}(p)$ for the expected sum of the $s$-th powers in row $n$, with the initial row numbered zero.

For every real $s\ge1$ and $1/2\le p\le1$, the limit
$$
\gamma_s(p)=\lim_{n\to\infty} U_{n,s}(p)^{1/n}
$$
exists and is continuous and nondecreasing in $p$. A calculation to finite depth $t$ brackets the rate with an upper-to-lower ratio at most $(t+1)^{s/t}$. For $s=1$ we can use the **sharp finite-block bounds over all initial rows**. At $p=1/2$, depth ten and the exact second moment give $1.35840<\gamma_1(1/2)\le\sqrt2$. Combining the mass bounds with second-moment interpolation proves almost-sure divergence of the mean of the quarter powers of entries in a triangular prefix at every bias $p\ge1/2$. [Second-moment proof](quarter-moment.md) [Fractional moments](fractional-moments.md) · [Original problem](https://mathoverflow.net/questions/479618)

## One descendant and its parents

Let $F_{t,s,p}(w)$ be the expected $s$-th power of one descendant whose $t+1$ ancestors in its initial row are the nonnegative vector $w$. It depends only on the finite cone above that descendant. The function is homogeneous of degree $s$, jointly convex, and nondecreasing in each input coordinate. Homogeneity follows by scaling the entire evolution. For convexity and coordinate monotonicity, induct in $t$, starting with $x\mapsto x^s$.

For convexity, fix the first row of coins and interpolate between two parent vectors. Both possible child functions are convex, so each interpolated child is bounded above by the corresponding interpolation of children. Apply coordinate monotonicity and then joint convexity at depth $t-1$, and average the first coins.

For coordinate monotonicity, let $f$ be an increasing convex function of one nonnegative child value. Its even extension $G(z)=f(|z|)$ is convex. For $a,b\ge0$ the expected value of $f$ at the child is
$$
(1-p)\{G(b+a)+G(b-a)\}+(2p-1)f(b+a).
$$
The bracket is an even convex function of $a$, hence increasing for $a\ge0$. The second term is increasing there as well. Increasing one parent changes the distributions of at most two children. Their coins are independent conditional on the parents, so replace the affected distributions one at a time, conditioning on the other child values. Each one-coordinate slice of the depth-$t-1$ function qualifies as $f$. This completes the induction. Increasing $p$ also increases $F$: first apply induction to the remaining $t-1$ rows, then couple the first coins using independent uniform random variables. A switch from difference to sum increases the corresponding coordinate. [Lean proofs of the even extension and scalar comparison](lean/PascalGrowthRate.lean)

## Sharp coefficients for the expected mass

Fix $t\ge1$, suppress $p$, and put $F=F_{t,1,p}$. Let $e_j$ be its $j$-th coordinate vector. Define
$$
v_t=F(\mathbf1),\qquad u_t=\sum_{j=0}^t F(e_j)=U_{t,1}(p).
$$
The identity for $u_t$ follows by listing the windows of the singleton initial row. If any finite initial row has mass $M$, the expected mass after $t$ updates is between $M v_t$ and $M u_t$. Indeed each possible descendant corresponds to a window $w_i$ of length $t+1$ in the zero-padded row. Every column of this list sums to $M$. Convexity and degree-one homogeneity give subadditivity, so
$$
M v_t=F\left(\sum_i w_i\right)\le\sum_i F(w_i)
\le\sum_{i,j}(w_i)_j F(e_j)=M u_t.
$$
A singleton attains the upper bound. A run of $m>t$ ones has $m-t$ full windows and at most $2t$ boundary windows. Every boundary window contributes at most $v_t$ by monotonicity. Dividing by $m$ and letting $m$ increase proves sharpness of the lower bound. Also $v_t\le u_t\le(t+1)v_t$, since $e_j\le\mathbf1$. All coefficients are positive, for instance by the all-sums event. [Lean proof of the window bounds](lean/PascalGrowthRate.lean)

## Passing to long rows

Fix $t$ and write $n=kt+r$, $0\le r<t$. Starting with $r$ updates and conditioning successively on each block gives $u_r v_t^k\le u_n\le u_r u_t^k$. Thus the lower and upper limiting $n$-th roots lie in
$$
[v_t^{1/t},u_t^{1/t}].
$$
The endpoint ratio is at most $(t+1)^{1/t}$, which tends to one. The limiting roots are positive and finite by the depth-one bounds. They therefore coincide.

For higher moments put $d=t+1$, $F=F_{t,s,p}$ and $u_{t,s}=\sum_j F(e_j)=U_{t,s}(p)$. Monotonicity and homogeneity give $F(w)\ge\max_j w_j^s F(e_j)$. Convexity applied to the $d$ vectors $d w_j e_j$ gives $F(w)\le d^{s-1}\sum_j w_j^s F(e_j)$. After summing over all windows, any initial row with power sum $S$ has expected power sum after $t$ steps between
$$
S u_{t,s}/d\quad\text{and}\quad S d^{s-1}u_{t,s}.
$$
Apply the same block argument. The endpoint ratio after taking $t$-th roots is at most $d^{s/t}$. For each fixed $s$, this bound is independent of $p$, and the bracket contains $u_{t,s}^{1/t}$. Hence $t^{-1}\log u_{t,s}$ converges uniformly to $\log\gamma_s$ on $[1/2,1]$. Each $u_{t,s}$ is positive, nondecreasing there and polynomial in $p$ by finite coin enumeration. This proves continuity and monotonicity of the rate. As a check, for $p=1/2$ the conditional second moment of one child is $a^2+b^2$, so $U_{n,2}=2^n$ exactly.

## Exact calculation at one half

From this directory run the following command with Python 3. It evaluates both first-moment coefficients as rational numbers.

```sh
python3 finite_growth.py 1/2 9
```

| Depth | Lower coefficient $v_t$ | Upper coefficient $u_t$ |
| --- | ---: | ---: |
| 9 | $16970742016419/1099511627776$ | $2822971/65536$ |

For $p=h/D$, the recursion builds each possible next window, multiplying its weight by $h$ or $D-h$ for each coin. Equal child vectors have their weights added. A cone of depth $t$ uses $t(t+1)/2$ coins, so dividing the weighted sum by $D^{t(t+1)/2}$ gives its expectation. Reflection preserves the law and degree-one homogeneity factors out common divisors. [Exact calculator](finite_growth.py)

For $0<s\le1$, the bound $M_t\le2^t M_0$ implies that uniform expected mass growth at rate $R$ gives expected growth of $M_t^s$ at rate $2^{s-1}R$. If $2^{1-s}<\gamma_1(p)$, choose a finite $t$ with $v_t^{1/t}>2^{1-s}$, using the shrinking brackets. Iterating that block and bounding the finitely many remainders below gives the needed uniform mass estimate on every starting row. The stationarity and truncation argument then proves divergence both in expectation and almost surely for the prefix mean of the $s$-th powers when $1/2\le p<1$. At $p=1$ the expected bound applies directly to the deterministic triangle. Depth nine suffices whenever $s>1-\log_2(v_9(1/2))/9$, approximately $0.56132057$. In particular $s=9/16$ works since $16970742016419^{16}>2^{63}\,1099511627776^{16}$. [Exact Lean comparison](lean/PascalGrowthRate.lean) · [Stationarity and truncation proof](fractional-moments.md)
