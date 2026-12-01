# Fractional moments of the randomized Pascal triangle

Write $q=9/50$, $r=10001/10000$ and let $p$ be the probability that a child uses the sum of its two parents. For $0<p<1$ define

$$
R(p)=\max\left\{r\min(1,(p/q)^4),\
p^2+\sqrt{p^4+4p(1-p)}\right\}.
$$

For every fixed $0<s\le1$ with $R(p)>2^{1-s}$, the mean of the $s$-th powers in the first $N$ rows tends to infinity almost surely and in expectation. In fact the expected sum of the $s$-th powers in row $n$ grows at least as fast as a positive constant times $(2^{s-1}R(p))^n$. At $p=1$ both conclusions hold for all $0<s\le1$ by the same finite-row estimate with deterministic mass growth $2$.

At $p=1/2$, for example, $R=(1+\sqrt{17})/4$, which proves divergence already at $s=2/3$ since $(1+\sqrt{17})^3>128$. For every $p\ge9/50$ it suffices that $s>1-\log_2(10001/10000)$. For the ordinary arithmetic mean the sufficient condition extends to $p>(9/50)(10000/10001)^{1/4}$, approximately $0.179995500281$. For the first moment, the row-mass comparison further lowers the sufficient threshold to approximately $0.179977776178$. [Sharper first-moment bound](four-sites/coupling.md) [Original question](https://mathoverflow.net/questions/479618) · [Four-site interval certificate](four-sites/interval-180.md)

For $1/2\le p\le1$, a depth-nine bound improves the sufficient exponent to $s>1-\log_2(16970742016419/1099511627776)/9$, which includes $s=9/16$. More generally, the same argument applies whenever $2^{1-s}<\gamma_1(p)$, where $\gamma_1$ is the limiting expected mass growth rate. [Sharp block bounds and proof](growth-rate.md)

A second-moment estimate sharpens this to every $s\ge1/4$ for every $p\ge1/2$. At the fair coin it suffices that $s>0.208148$, which includes $5/24$. [Proof and exact polynomial certificate](quarter-moment.md)

## Two bounds for the mass of an arbitrary finite row

Start with any nonnegative finitely supported row, extend it by zeros, and update all adjacent pairs with independent $p$-coins. Index a child at $j$ by its parents $j-1,j$. Denote total mass by $M$ and total variation by $V=\sum_j|x_j-x_{j-1}|$.

**Four consecutive entries.** For each fixed bias above $q$, use the certified positive potential $P$ for the interval containing that bias. At and below $q$ use the certificate for $[9/50,73/400]$. Let $F$ be its sum over all four-entry windows. There are constants $a,b>0$ with $aM\le F\le bM$ on every nonnegative finite row. Summing the local growth inequality cancels the flux and gives $\mathbb E[F_{\rm next}\mid x]\ge r F(x)$ for $p\ge q$. For $0<p<q$, an outcome of the four coins with $h$ heads has likelihood relative to the $q$-law equal to $(p/q)^h((1-p)/(1-q))^{4-h}\ge(p/q)^4$. Since $P$ is nonnegative on every child window, its $p$-expectation is at least $(p/q)^4$ times its $q$-expectation. Summing again gives growth factor $r(p/q)^4$. This comparison weights the child potential before the signed flux is introduced. [Local inequality and coercivity](four-sites/interval-180.md)

**Mass and variation.** The second factor in $R(p)$ is Vamshi Jandhyala’s row-growth factor (Theorem 1). We give its finite-row proof here because the fractional-moment argument starts from arbitrary truncated rows. [Jandhyala’s preprint and formalization](https://vamshij.com/research/randomized-pascal-triangle/)

Conditional on the row,
$$
\mathbb E M_{\rm next}=2pM+(1-p)V,\qquad
\mathbb E V_{\rm next}\ge4p(1-p)M-2p(1-p)V.
$$
For the second inequality, two adjacent children are independent given the parents. Write their low and high possible values as $u,U$ and $v,V'$ respectively. The two opposite coin outcomes contribute $p(1-p)(|U-v|+|u-V'|)$ to their expected absolute difference. The triangle inequality bounds this below by $p(1-p)((U-u)+(V'-v))$. Summing over adjacent children counts each range twice. The range at $j$ is $2\min(x_{j-1},x_j)$ and $\sum_j\min(x_{j-1},x_j)=M-V/2$.

Put $\rho=p^2+\sqrt{p^4+4p(1-p)}$ and $\lambda=(1-p)/(\rho+2p(1-p))$. The identity $\rho^2=2p^2\rho+4p(1-p)$ gives
$$
\mathbb E[M_{\rm next}+\lambda V_{\rm next}\mid x]\ge\rho(M+\lambda V).
$$
Here $0\le V\le2M$, so this potential is comparable to $M$. Taking the better of the two potentials, iterating and using comparability at the two endpoints gives a constant $c_p>0$, independent of the initial row and of $t$, such that $\mathbb E[M_t\mid x]\ge c_p R(p)^t M_0$. [Lean check of the two-coin inequality and the drift algebra](lean/PascalFractionalMass.lean)

## From finite mass growth to fractional moments

For a finite initial row with $M_0>0$, every realization satisfies $M_t\le2^t M_0$. For $0<s\le1$ the graph of $z^s$ lies above the chord from zero to that upper endpoint. Consequently,
$$
\mathbb E[M_t^s\mid x]\ge (2^t M_0)^{s-1}\mathbb E[M_t\mid x]
\ge c_p(2^{s-1}R(p))^t M_0^s .
$$
When $M_0=0$ the same conclusion holds. A row's sum of $s$-th powers is at least its total mass to the power $s$. A singleton initial row therefore gives the stated expected row bound, and the last row divided by $N(N+1)/2$ suffices for the expected prefix mean. [Lean proof of the finite-outcome interpolation](lean/PascalFractionalMass.lean)

On the interval $p\ge199/1000$, Lean also checks the expected row lower bound and the divergence of the expected prefix $s$-moment directly for the project’s random rows, assuming $0<s\le1$ and $(10001/10000)2^{s-1}>1$. This version bounds each entry in row $n$ by $2^n$ and applies the chord inequality separately to each entry. [Formal row and prefix theorems](lean/PascalFractionalRows.lean)

## Why individual triangles also diverge

Suppose a realization has a subsequence with bounded prefix $s$-moment. Sample a site uniformly in each such triangular prefix and center the zero-extended parent row at that site. Every fixed integer offset has bounded $s$-moment under these empirical laws, because shifting the sites within one row samples a subset of that row plus zeros. Markov's inequality gives tightness in every finite window. Diagonal extraction and consistency therefore give a law $\mu$ on two-sided rows with $\mathbb E_\mu X_0^s<\infty$. The loss of at most two sites per row in a one-site shift makes $\mu$ translation invariant.

On a single probability-one event, $\mu$ is invariant under one full independent update as well. Indeed for each exact word of each finite length, its actual child count minus its conditional expected count has row variance $O(n+1)$ in row $n$, with a constant depending on word length. Conditional independence holds on disjoint sets of child coins. The expected sum of the absolute row errors through height $N$ is $O(N^{3/2})$. Markov's inequality at dyadic heights, Borel–Cantelli and enclosure by the next dyadic height give vanishing normalized errors along all $N$. The bottom row and horizontal shift cost $O(1/N)$ for the bounded word indicators. The conditional probability of the word depends on only one more parent site, so finite-window convergence passes this identity to $\mu$. Countably many words suffice. The residue law also gives $\mu(X_0\equiv2\bmod4)=1/2$, hence $d=\mathbb E_\mu X_0^s>0$. [Prefix and stationarity argument](sample-paths.md) · [Almost-sure residue law](../blocks/README.md)

Sample $X$ from $\mu$ and update with fresh coins for $t$ rows. Also run the same coins starting from the truncation of $X$ to $[0,m-1]$, where $m>t$. Let $B_m=\sum_{i=0}^{m-1}X_i$ and let $T$ be the total mass of the finite evolution at time $t$. On $[t,m-1]$ the two evolutions coincide because their cones of dependence are inside the truncation. There are only $2t$ other possible nonzero sites of the finite evolution. At each such site $j$ the entry is bounded by $2^t\sum_{i=j-t}^j X_i$, by the ordinary binomial recursion. Subadditivity of the $s$-th power and stationarity of the full evolution give
$$
\mathbb E T^s\le\mathbb E B_m^s+2t(t+1)2^{ts}d .
$$
Indeed the interior contributes at most the $s$-th power of the full updated block mass on $[0,m-1]$, whose law is that of $B_m$. Each of the remaining sites contributes at most $2^{ts}(t+1)d$ in expectation.

The finite-row lower bound gives $\mathbb E T^s\ge c_p(2^{s-1}R(p))^t\mathbb E B_m^s$. Concavity gives $\mathbb E B_m^s\ge m^s d$ by applying Jensen's inequality to the $m$ sites of each sample. Also $\mathbb E B_m^s\le m d$, so division is legitimate. For fixed $t$, divide by $\mathbb E B_m^s$ and send $m$ to infinity. It follows that $c_p(2^{s-1}R(p))^t\le1$ for every $t$. This contradicts $2^{s-1}R(p)>1$ and rules out a bounded subsequence.
