# Divergence of the quarter moment at every sum bias from one half to one

Let $X_{n,j}$ be the entries in the randomized Pascal triangle started from one. For every fixed $1/2\le p\le1$, the average of $X_{n,j}^{1/4}$ over the first $N$ rows tends to infinity almost surely and in expectation. Since the entries are nonnegative integers, the conclusion holds for every exponent $s\ge1/4$ as well. At $p=1/2$, the same argument works for every $s>0.208148$, including $5/24$.

## A second-moment bound uniform in the starting row

Write $M_n$ for the total mass at time $n$ and $Q_n$ for the sum of the squares. For one child with parents $a,b$, its expected square is
$$
a^2+b^2+2(2p-1)ab\le 2p(a^2+b^2).
$$
After summing the children, $\mathbb E[Q_{n+1}\mid X_n]\le 4p Q_n$. A singleton seed has at most $n+1$ descendant sites. Cauchy–Schwarz therefore gives $\mathbb E M_n^2\le(n+1)(4p)^n$ for that seed. In particular the fair-coin limiting expected mass growth rate satisfies
$$
1.35840<\gamma_1(1/2)\le\sqrt2,
$$
where the lower bound is the exact depth-ten coefficient below. [Lean proof of the child inequality](lean/PascalGrowthInterpolation.lean) · [Existence and lower bounds for the rate](growth-rate.md)

For an arbitrary finite initial row $x$, let $H_n(x)=\mathbb E[M_n^2\mid x]$. On any fixed finite initial interval this function is convex, coordinatewise increasing and homogeneous of degree two. Indeed the terminal observable $(\sum_i y_i)^2$ has all three properties on the nonnegative orthant. The backward induction for a single descendant applies verbatim to this observable on the entire finite output interval. Each first-layer child uses an independent coin, and the one-coordinate comparison holds conditional on all other children. If the initial mass is $m>0$, write $x=\sum_j(x_j/m)(m e_j)$ and apply convexity. Every singleton $e_j$ has the same mass distribution by translation. Hence
$$
\mathbb E[M_n^2\mid x]\le m^2(n+1)(4p)^n.
$$
The bound also holds when $m=0$. [Convexity induction and scalar comparison](growth-rate.md)

## Interpolating a positive mass drift

For any finite-block lower growth factor $R=v_t(p)^{1/t}$, the sharp lower bounds give $\mathbb E[M_n\mid x]\ge cR^n m$, with $c>0$ depending on $p,t$ and independent of the initial row and $n$. To see this, iterate complete blocks and use the least ratio $v_r/R^r$ among the $t$ possible remainder lengths, taking $v_0=1$.

For $0<s<1$, apply Hölder to $M_n=(M_n^s)^{1/(2-s)}(M_n^2)^{(1-s)/(2-s)}$. With the two uniform estimates this gives
$$
\mathbb E[M_n^s\mid x]\ge
c^{2-s}(n+1)^{s-1}\left(\frac{R^{2-s}}{(4p)^{1-s}}\right)^n m^s .
$$
Apply it first to nonzero starting mass, where the moments divided out are positive, and then separately to the zero row. The sum of the $s$-th powers in a row dominates $M_n^s$. Thus if the exponential factor exceeds one, the expected prefix mean from a singleton diverges. In the almost-sure argument, a bounded prefix subsequence would give a stationary law with a positive, finite $s$-moment. Apply the estimate to a length-$m$ truncation of this law and then let $m$ tend to infinity at fixed $n$. The edge error disappears and forces the multiplier of the initial mass to the power $s$ to be at most one for every $n$. The exponential growth contradicts this. This stationarity argument applies for $p<1$. At $p=1$ the triangle is deterministic and the expectation estimate suffices. [Lean proof of the weighted Hölder step](lean/PascalGrowthInterpolation.lean) · [Full stationarity and boundary-error argument](fractional-moments.md)

In particular, the criterion may be written $\gamma_1(p)^{2-s}>(4p)^{1-s}$, since the finite lower factors approach $\gamma_1(p)$.

## An exact certificate over the full bias interval

At $s=1/4$, depth nine suffices if $v_9(p)^7>(4p)^{27}$. The depth-nine cone contains 45 independent coins. Write
$$
v_9(p)=\sum_{j=0}^{45} c_j p^j(1-p)^{45-j},
$$
where $c_j$ is the sum of the descendant values over all histories with $j$ heads, starting from the all-ones window. The coefficients are integers between zero and $2^{54}$ since the descendant is at most $2^9$. Compute them in a single run of the exact finite-window recursion at $p=B/(B+1)$ with $B=2^{55}$. The base-$B$ digits of $(B+1)^{45}v_9(p)$ are precisely the $c_j$.

Set $p=(1+2x)/(2+2x)$ for $x\ge0$ and let $A(x)=\sum_j c_j(1+2x)^j$. After clearing positive denominators the inequality becomes
$$
A(x)^7-[4(1+2x)]^{27}(2+2x)^{288}>0.
$$
All 316 coefficients of this polynomial are strictly positive. At $p=1$ the check reads $512^7>4^{27}$. The following command recomputes the cone counts and checks every coefficient using Python integers. [Certificate program](quarter_moment.py) · [Finite-window recursion](finite_growth.py)

```sh
python3 quarter_moment.py
```

## A sharper result for a fair coin

At $p=1/2$ depth ten gives
$$
v_{10}=12044155917091561/562949953421312,\qquad
u_{10}=127641831/2097152 .
$$
Set $a=(\log_2 v_{10})/10$. The sufficient condition becomes $s>(1-2a)/(1-a)$, whose right-hand side is approximately $0.208147722$. The rational exponent $5/24$ passes by the exact comparison $12044155917091561^{43}>2^{190}\,562949953421312^{43}$. [Lean comparison](lean/PascalGrowthInterpolation.lean)

```sh
python3 finite_growth.py 1/2 10
```
