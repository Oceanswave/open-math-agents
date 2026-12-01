# Almost-sure divergence of the average entry

In the randomized Pascal triangle, independently form each interior entry as a sum with probability $p$ and an absolute difference otherwise. For every fixed $1/5\le p\le1$, the average of the entries in the first $N$ rows tends to infinity almost surely. At every fixed $0<p<1$, the empirical average of the $s$-th powers also tends to infinity almost surely whenever $s$ is a positive integer with $2^s p^2\ge1$. The proof below uses the one-fifth certificate. [Original question](https://mathoverflow.net/questions/479618)

A four-site certificate extends the first-moment conclusion to $37/200\le p\le1$. [Extended bias range](four-sites/README.md)

## A positive local observable

Let $P,H$ be the potential and flux of the one-fifth certificate. For nonnegative parents $a,b,c,d$, let $L=(a,b,c)$, $R=(b,c,d)$ and let $Y$ be the triple of children made by updating the three parent pairs independently. For every $1/5\le p\le1$ the certificate gives

$$
\mathbb E[P(Y)\mid a,b,c,d]\ \ge\ \frac{10001}{10000}
  \left(\frac{P(L)+P(R)}2+H(L)-H(R)\right).
$$

Both $P$ and $H$ are bounded in absolute value by a constant times the sum of their arguments. The following lower bound is the extra property needed to work with typical individual triangles. [Local growth inequality and coefficient definitions](README.md)

$$
P(x,y,z)\ \ge\ 53034(x+y+z)\qquad(x,y,z\ge0).
$$

To verify it, for each positive coefficient $w$ and form $v=ax+by+cz$ choose an integer slope $t$ with $|t|\le w$. Then $w|v|\ge tv$. For a negative coefficient use $w|v|\ge w(|a|x+|b|y+|c|z)$. The supplied slopes give total coefficients $(48144,53034,48144)$ from the absolute-value terms. Adding $4890(x+z)$ gives the displayed bound. The table of slopes and the complete check use exact Lean arithmetic. In the growth Lean package, run `lake build +PascalCoercive`. [Lean lower bound](lean/PascalCoercive.lean)

## A finite-mean subsequence would give a stationary local law

Pad each row with zeros. Write $D_N=N(N+1)/2$ and sample a start $(n,j)$ uniformly among $0\le j\le n<N$ in one realization. Let $Q_N$ be the empirical law of the four consecutive entries starting there. The left and right triples in these windows have asymptotically identical frequencies for each bounded test, since shifting the sum by one loses at most two terms per row.

For a bounded triple test $f$ with $|f|\le1$, write $Kf(a,b,c,d)$ for its mean after the three fresh updates. In a fixed row sum the differences $f(Y)-Kf(a,b,c,d)$ over all starts. Conditional on that row, the differences have mean zero. Starts at distance at least three use disjoint coins, so their differences are conditionally independent. Each absolute difference is at most two. The conditional variance of the row sum is therefore at most $20(n+1)$. The expected sum of the absolute row sums through the first $N$ rows is $O(N^{3/2})$. Dividing by $D_N$ and using Markov's inequality on dyadic $N$ gives summable failure probabilities for every fixed positive tolerance. Borel–Cantelli and dyadic enclosure of the nonnegative numerator give convergence to zero along all $N$. Do this simultaneously for indicators of each exact triple in the countable space of triples of nonnegative integers.

The actual child triples start at $(n+1,j+1)$. Their average differs from the original left-triple average by $O(1/N)$ for each of these bounded tests, owing to the bottom row and the omitted left edge. Zero padding respects the update everywhere, including the endpoints where a zero parent copies the other parent.

Suppose a realization on this probability-one event has a subsequence of prefixes with mean bounded by $M$. Under the corresponding laws $Q_N$, each of the four coordinate means is at most $M$, since a fixed offset only samples a subset of a row's entries plus zeros. Markov's inequality gives tightness on the countable set of quadruples. Pass to a further weakly convergent subsequence, with limit $Q$. All four means under $Q$ are finite by truncation. Bounded functions on this discrete space pass to the limit. The two observations above show that the left triple $L$, the right triple $R$, and the randomly updated triple $Y$ under $Q$ all have the same law. Equality on exact triple indicators suffices.

## The contradiction

For $1/5\le p<1$, also intersect with the probability-one event on which half the entries have residue two modulo four. Weak convergence preserves this bounded indicator, so under $Q$ the first parent is at least two with probability at least one half. The lower bound for $P$ gives $\mathbb E_QP(L)>0$. All potential and flux expectations are finite, including for the children since each is at most the sum of its parents. Integrate the growth inequality under $Q$. The two identical flux expectations cancel, and the three potential expectations agree. It follows that

$$
\mathbb E_Q P(L)\ \ge\ (10001/10000)\mathbb E_Q P(L),
$$

which contradicts positivity. Hence a subsequence of bounded prefix means cannot exist. For $p=1$ the row sums are deterministically $2^n$, yielding the same divergence directly. The residue estimate, growth inequality and coercive lower bound are machine checked. The compactness and probability argument is given in this text. [Single-realization residue law](../blocks/README.md)

## Higher moments at every positive bias

Fix an integer threshold $t\ge2$. At an interior parent $b\ge t$ flanked by $a,c$, if $a\ge c$ require the upper head on $(a,b)$; if $a<c$ require it on $(b,c)$. In the first case the two children sum to at least $a+b+|b-c|\ge2b$. The second case follows by symmetry. Require one more head at their common child. The two required heads have conditional probability $p^2$, and this grandchild is at least $2t$. Different parent starts give distinct grandchild sites. [Two-step amplification](../proof.md)

For each start, take the indicator of this two-head success times the indicator that the parent exceeds or equals $t$. Subtract its mean conditional on the whole parent row. At sufficiently separated starts in the same row the sets of fresh coins are disjoint, and all centered summands have absolute value at most one. The same row-variance and dyadic argument as above makes their prefix average tend to zero almost surely. The omitted two bottom rows cost $O(1/N)$ in a bounded frequency. Thus, writing $d(t)$ for the lower limiting frequency of entries at least $t$, one has $d(2t)\ge p^2d(t)$ almost surely, simultaneously for all integer $t\ge2$. The residue law gives $d(2)\ge1/2$.

For each integer $s\ge1$, every nonnegative integer $a$ satisfies $a^s\ge\sum_{k<K}2^{ks}\mathbf1_{\{a\ge2^{k+1}\}}$ by the finite geometric sum. The lower limiting empirical $s$-th moment is therefore at least $\tfrac12\sum_{k<K}(2^s p^2)^k$ for every $K$. This tends to infinity when $2^s p^2\ge1$, including equality.
