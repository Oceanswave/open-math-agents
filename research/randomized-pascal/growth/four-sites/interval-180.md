# Divergence of the ordinary mean from a four-site certificate at 9/50

For every fixed sum probability
$$p>\frac{1737590360661}{9654471777361}\approx0.179977776178,$$
the arithmetic mean over all entries of the first $N$ rows of the randomized Pascal triangle tends to infinity almost surely and in expectation. Starting from a single $1$, the expected sum $S_n$ of row $n$ grows exponentially. For $9/50\le p\le1$ there is a uniform bound
$$\mathbb E S_n\ge\frac{100000007}{200940797}\left(\frac{10001}{10000}\right)^n.$$
The original question asks for divergence at every positive bias. [Problem statement](https://mathoverflow.net/questions/479618)

## Proof on the new interval

Take $q=9/50$, $h=73/400$ and $r=10001/10000$. For a nonnegative row padded by zeros let $\Phi$ be the sum of a continuous piecewise linear potential $P$ over all consecutive four-tuples. Its 89 absolute-value features and the coefficients of an antisymmetric flux $H$ are listed in the certificate. Let $L,R$ denote the overlapping four-tuples in a five-parent window and $Y$ the four children between consecutive parents. The local inequality is
$$\mathbb E P(Y)\ge r\left[\tfrac12(P(L)+P(R))+H(L)-H(R)\right].$$

For each parent ordering and each $j$ from 0 to 4, assign bias $h$ to a uniformly random $j$-subset of the four children and bias $q$ to the others. Exact integer comparisons on subdivided cones verify the local inequality for all these choices. Reversal symmetry leaves 300 checks with **522,007 certified leaves**. Independently choosing high bias at each site with probability $(p-q)/(h-q)$ mixes these five verified laws and gives independent coins of bias $p$ throughout $[q,h]$. [Integer coefficients](p018/certificate.json) · [Cone witnesses](p018/cones.json.gz) · [Proof of the cone test](README.md)

The normalized minimum of $P$ on four nonnegative entries summing to one is $261657639/19$, computed over 41,641 rays. Each row entry occurs in four windows, so $M S\le\Phi\le U S$ with $M=1046630556/19$ and $U=312461698$. The unit seed has potential $199999970$. Summing the local inequality cancels the flux and gives $\mathbb E S_n\ge(99999985/156230849)r^n$ on $[q,h]$. The earlier certificates cover $[h,1]$ with the common prefactor displayed above. A bounded subsequence of the prefix means would yield a stationary window law of finite positive mean, contradicting the same local growth inequality. [Earlier interval](interval-1825.md) · [Stationary limit](../sample-paths.md) · [Positivity from residues](../../blocks/README.md)

## Biases just below 9/50

The one-sided slopes in the four coordinates of $P$ are $44856280$, $56772493$, $56772493$, $44856280$. Put $A=(q-p)203257546/(1-p)$. Coupling the coins at $p$ and $q$ gives a growth factor $B=(rM-2A)/(M-A)$ for $\Phi-AS$. The condition $A<M(r-1)$ is exactly the strict threshold above. On this range below $q$ we have $B>1$ and $\mathbb E S_n\ge [(199999970-A)/(312461698-A)]B^n$. The coupled stationarity inequality excludes finite positive mean there as well. [Bias comparison proof](coupling.md) · [Lean verification of the transfer](../lean/PascalBiasCoupling.lean)

Run the following two commands from this directory using Python 3.10 or newer. Each works with integer and rational arithmetic.

~~~sh
python3 verify.py p018
python3 coupling.py p018
~~~
