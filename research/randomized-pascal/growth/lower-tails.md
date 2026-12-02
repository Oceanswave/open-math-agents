# Exponential lower tails for randomized Pascal row mass

Start with a single one. Each child independently takes the sum of its two parents with probability $p$, and their absolute difference otherwise. Write $M_n$ for the sum of row $n$. For every fixed $3/8\le p\le1$, every $n\ge0$ and every $0<\epsilon\le1/250$,
$$
  \Pr\!\left\{\log M_n\le n(1/250-\epsilon)\right\}
  \le \exp(-n\epsilon^2/72).
$$
In particular $\mathbb E\log M_n\ge n/250$ and, almost surely, $\liminf_n n^{-1}\log M_n\ge1/250$. More strongly, the probability that any row $m\ge n$ falls at or below $m(1/250-\epsilon)$ in log mass is at most the same $\exp(-n\epsilon^2/72)$. The proof also gives a bound on inverse moments for every $0\le s\le1/2$,
$$
  \mathbb E M_n^{-s}\le\exp\big(n(18s^2-s/250)\big).
$$
This decays exponentially for $0<s<1/4500$. The original problem asks about the first moment at every positive bias. [Original question](https://mathoverflow.net/questions/479618)

## Two neighboring children

For a nonzero row $x$ padded by zeros, set $M=\sum x_i$, $T=\tfrac12\sum |x_{i-1}-x_i|$, $t=T/M$ and $b_i=\min(x_{i-1},x_i)$. The positive increments sum to $T$, so $0<t\le1$, $b_i\le T$ and $\sum b_i=M-T$. The next mass is $M'=2T+2\sum b_iH_i$ for fresh independent Bernoulli indicators $H_i$. Write $q=1-p$ and $\mu=\mathbb E[M'\mid x]=2M(p+qt)$.

Suppose $0<p\le1/2$. Choose an adjacent pair of children. Order them so the widths of their possible output intervals satisfy $A\ge B$, and write $d$ for the low endpoint of the first minus the low endpoint of the second. Each width is twice its corresponding $b_i$. Let $o=\mu-p(A+B)$, the conditional mean mass when both chosen coins are tails. In each of the four coin outcomes the absolute difference is fixed. Jensen's inequality for the reciprocal gives the following lower bound on the conditional expectation of their absolute difference divided by $M'$,
$$
  w|d|+u|d+A|+v|d-B|+h|d+A-B|,
  \qquad (w,u,v,h)=\left(\frac{q^2}{o},\frac{pq}{o+A},
  \frac{pq}{o+B},\frac{p^2}{o+A+B}\right).
$$
All denominators are positive since $M'\ge2T$. We have $u\le v\le w$ and $h\le w$. Using supporting lines of the last three absolute values at $d=0$ gives the lower bound $uA+vB+h(A-B)+w|d|+(u-v+h)d$. Since $|u-v+h|\le w$, the minimum occurs at $d=0$.

Put $C=o+qA+pB$. The value at zero satisfies
$$
  \frac{pq A}{o+A}+\frac{pq B}{o+B}+\frac{p^2(A-B)}{o+A+B}
  \ge \frac{pq(A+B)}{C}.
$$
For $A=B$ there is equality. For $A>B$, subtract the right side, multiply by $C/[p(A-B)]$, and rearrange. It suffices to prove
$$
  \frac{p C}{o+A+B}\ge q\left(\frac{pA}{o+A}-\frac{qB}{o+B}\right).
$$
The expression in parentheses is at most $po(A-B)/[(o+A)(o+B)]$, since $q\ge p$. Finally $(A-B)(o+A+B)=A(o+A)-B(o+B)\le A(o+A)$ and $qoA\le C(o+B)$. The formal proof checks the weighted median and rational inequality over the reals. [Lean proof](lean/PascalMedian.lean)

Since $C=\mu+(q-p)A\le\mu+2(q-p)T$, this gives a common denominator when summing over adjacent pairs. Include the boundary with dummy independent coins of zero width. Each width occurs twice, the total width is $2(M-T)$, and variation counts half the sum of the differences. Consequently
$$
   \mathbb E[t'\mid x]\ge \frac{pq(1-t)}{p+(2-3p)t},
   \qquad t'=T'/M'.
$$

## Uniform drift

For $3/8\le p\le1/2$ choose $c=27/40$. On $1/(k+2)\le t\le1/(k+1)$, the conditional expected log ratio is bounded below by the chord interpolating the two endpoint values $L_{k+1}(p),L_k(p)$, where $L_j(p)=\mathbb E\log[2(1+\operatorname{Bin}(j,p))/(j+1)]$. These functions are increasing in $p$. At small $t$ use the lower estimate $\log(2p)$. [Derivation of the log chords](log-shape.md)

Divide the bias interval into 250 intervals $[a,b]$ of width $1/2000$. On each of the first twenty shape intervals ($k=0,\dots,19$), let $F(t)$ be the chord at $a$. On $0\le t\le1/21$ take $F(t)=\log(2a)$. The numerator $pq$ is at least $a(1-a)$ and the variation denominator is at most $b+(2-3a)t$. The certificate verifies
$$
   (F(t)-ct-1/250)(b+(2-3a)t)+c a(1-a)(1-t)>0.
$$
It uses rational lower bounds for each logarithm from 72 terms of the atanh series, with its signed remainder bounded before rounding down. It tests both endpoints and the interior vertex whenever a quadratic attains a minimum there. The smallest of the 5,250 cleared-denominator margins exceeds $41987/10^8$. Run `python3 lower_tail_certificate.py` to reproduce the calculation. [Exact rational certificate](lower_tail_certificate.py)

Thus $Y=\log(M'/M)+c(t'-t)$ satisfies $\mathbb E[Y\mid x]\ge1/250$. For $p\ge1/2$ choose $c=q/[(1+p)(1+pq)]$. The previous compensated drift estimate then gives $\mathbb E[Y\mid x]\ge1/15$. Throughout the full range $0\le c\le27/40$. Summing the conditional drift and using $M_0=t_0=1$, $t_n\le1$ gives the expected-log bound. [Compensated drift for larger biases](log-mass.md)

## Inverse moments and deviations

We have $Y\le\log2+c<2$. The reciprocal estimate $\mathbb E[M/M'\mid x]\le1/(2p)$ yields $\mathbb E[e^{-Y}\mid x]\le e^c/(2p)\le4$, using $c<1$, $e<3$, and $p\ge3/8$. [One-row reciprocal estimate](log-mass.md)

For $0\le s\le1/2$, Taylor's theorem gives
$$
  e^{-sY}\le1-sY+\tfrac12 s^2 Y^2 e^{\max(0,-sY)}.
$$
On $Y\ge0$ the last factor $Y^2e^{\max(0,-sY)}$ is at most four. On $Y<0$ put $z=-Y$. From $e^{z/2}\ge z^2/8$ we get $z^2e^{sz}\le8e^z$. Lean checks this pointwise bound on the exponential remainder. [Laplace estimate](lean/PascalMedian.lean)

The conditional expectation of the factor is therefore at most $4+8\cdot4=36$, giving
$$
  \mathbb E[e^{-sY}\mid x]\le1-s/250+18s^2\le \exp(18s^2-s/250).
$$
Iterate by conditioning on the preceding rows. The sum of the increments through row $n$ equals $\log M_n+c(t_n-1)\le\log M_n$. This proves the inverse-moment estimate. Markov's inequality at $s=\epsilon/36$ gives the stated probability bound. For the bound uniform over future rows, write $S_m$ for the sum of the first $m$ compensated increments. Then $W_m=\exp(-sS_m-m(18s^2-s/250))$ is a nonnegative supermartingale with $W_0=1$. If any $m\ge n$ has $\log M_m\le m(1/250-\epsilon)$, then $S_m\le\log M_m$ implies $W_m\ge\exp(n\epsilon^2/72)$ at the same $s=\epsilon/36$. Stop at the first crossing of that level or a fixed horizon, whichever occurs first. The stopped expectation is at most one, so the crossing probability by that horizon is at most $\exp(-n\epsilon^2/72)$. Let the horizon increase to infinity. For every positive rational $\epsilon\le1/250$ these probabilities are summable in $n$, so Borel–Cantelli gives the almost-sure lower rate.

On the same probability-one event the prefix average of the $r$-th powers of the entries has lower exponential rate at least $r/250$ per row, for every real $r>0$. Indeed row $n$ contains an entry at least $M_n/(n+1)$ and the prefix contains $(n+1)(n+2)/2$ entries. For the expected prefix average the same conclusion follows from $\mathbb E M_n^r\ge\exp(r\,\mathbb E\log M_n)$.
