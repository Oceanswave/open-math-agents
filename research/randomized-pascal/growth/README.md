# Exponential growth for sum probability at least one fifth

Start with a single 1 and extend each row by zeros on both sides. From each adjacent pair form its sum with probability $p$ and its absolute difference otherwise, with fresh independent coins. Let $S_n$ be the sum of row $n$, starting at $n=0$. For every $1/5\le p\le1$ and every $n\ge0$,

$$
\mathbb E S_n\ \ge\ \frac{2000010}{3004850}\left(\frac{10001}{10000}\right)^n .
$$

Consequently the expected average entry among the first $N$ rows tends to infinity. Their total dominates $S_{N-1}$, and their number of entries is $N(N+1)/2$. The original question also asks about $0<p<1/5$, which the one-fifth certificate leaves open. Jandhyala previously gave a growth certificate for $p\ge29/125$. [Original question](https://mathoverflow.net/questions/479618/randomized-pascals-triangle-what-is-the-average-of-all-the-numbers) · [Jandhyala's result](https://vamshij.com/research/randomized-pascal-triangle/)

The accompanying Lean package formalizes both the quantitative row bound and divergence of the expected mean. [Lean proof and build instructions](lean/README.md)

The average also diverges almost surely over the same range of biases. The proof combines a positive lower bound for the local potential with the residue law for a typical triangle. [Single-realization proof](sample-paths.md)

The four-site certificates and bias comparison prove divergence for $1737590360661/9654471777361<p\le1$. [Certificate at 9/50 and bias comparison](four-sites/interval-180.md) A second Lean-checked certificate proves expected divergence for $199/1000\le p\le1$. [Four-site proof](four-sites/interval-1825.md) · [Lean extension](lower-bias/README.md)

For biases at least one half, the expected row power sums have a continuous exponential growth rate for every real exponent at least one. The sharp finite-block bounds and a second-moment estimate give almost-sure divergence of the prefix mean at exponent $1/4$ throughout this bias range and at $5/24$ for a fair coin. [Growth rates](growth-rate.md) · [Fractional-moment proof and certificate](quarter-moment.md)

## A local inequality

The accompanying certificate specifies integers $d,e,f$ in the fields `center`, `ends` and `flux`. Each row of `features` contains five integers $(a,b,c,A,B)$. For a triple $(x,y,z)$ write $L=ax+by+cz$ and $L'=cx+by+az$. Define

$$
\begin{aligned}
P(x,y,z)&=2dy+2e(x+z)+\sum A(|L|+|L'|),\\
H(x,y,z)&=2f(x-z)+\sum B(|L|-|L'|).
\end{aligned}
$$

For a nonnegative quadruple $(x,y,z,w)$ let $X,Y,Z$ be the three children from its adjacent pairs. Write $P_l,P_r$ for $P$ on its left and right triples and use the same convention for $H$. The certificate proves

$$
\mathbb E P(X,Y,Z)\ \ge\ \frac{10001}{10000}
\left(\frac{P_l+P_r}{2}+H_l-H_r\right).
$$

To cover the whole interval of biases, independently force each coin to choose the sum with probability $t=(5p-1)/4$. At the remaining sites use a coin of bias $1/5$. Each resulting coin has bias $p$. For each $i$ from 0 to 3, choose a uniformly random subset of exactly $i$ positions to force and use the base coins elsewhere. The checker verifies the displayed inequality separately for each of these four distributions. The unconditional distribution is their mixture with respective weights $\binom3i t^i(1-t)^{3-i}$.

## Why the checks cover all parents

Fix the order of the four parent values. Write the smallest as the first increment and each successive difference as another increment, so all four increments are nonnegative. Every possible child value is a linear form in the increments. After expanding the eight possible child triples, each control inequality has a homogeneous left-minus-right difference of the form $\ell(v)+\sum_h c_h|h\cdot v|$.

Intersect the nonnegative orthant with $\sum_j v_j=1$. Cut this simplex by every plane $h\cdot v=0$ appearing in the four controls. All four expressions are linear on each resulting closed polytope and attain their minima at vertices. Every vertex lies on three linearly independent homogeneous boundary planes in addition to the normalization plane. Include the four coordinate planes when forming the list. The signed $3\times3$ minors of every rank-three triple of normals give a null direction. Keep each direction that can be oriented into the orthant and divide by the greatest common divisor of its coordinates. This enumerates every vertex up to positive scale. Extra directions and repeated vertices on chamber boundaries preserve the test. At the zero vector all expressions vanish.

The verifier expands the four distributions with integer weights of denominator $3\cdot5^3$, clears the growth-rate denominator and checks all four inequalities on every retained direction in all 24 parent orders. The total is 5,593,688 integer comparisons. The smallest cleared surplus on a primitive direction is 2,406,389,250. Dot products have explicit integer range bounds, with arbitrary-precision arithmetic for the final sums if needed. [Certificate](certificate.json) · [Verifier](verify.py)

## From triples to rows

For a row $u$ with finite support set $F(u)=\sum_{j\in\mathbb Z}P(u_j,u_{j+1},u_{j+2})$. Sum the local inequality over all quadruples in a parent row. The two shifted sums of $H$ cancel. Each shifted sum of $P$ equals $F(u)$. A pair containing a zero produces the other parent's value for either coin outcome, so the same calculation includes the two endpoints. Conditional on the parent row, each individual child triple uses three independent choices. Linearity of expectation accommodates overlaps between triples. Thus $\mathbb E F(u_{n+1})\ge(10001/10000)\mathbb E F(u_n)$.

For the singleton initial row, the sum of the three nonzero candidate terms is $2d+4e+2\sum A(|a|+|b|+|c|)=2000010$. For any nonnegative row the triangle inequality gives $|F(u)|\le KS(u)$ with $K=2|d|+4|e|+2\sum |A|(|a|+|b|+|c|)=3004850$. Iterating the expectation inequality and applying this upper bound proves the stated estimate.

## Reproduce

From this directory, with Python 3 and NumPy installed, run

```sh
python3 verify.py certificate.json
```

The output gives the order, ray count and minimum cleared surplus for each of the 24 orders, followed by the total comparisons and the initial value. Use `--one 0` through `--one 23` to check an individual order.
