# Almost-sure exponential growth from bias 39/100

Let $M_n$ be the sum of row $n$ in the randomized Pascal triangle, starting from a single one. For each fixed $39/100\le p\le1$,
$$
  \mathbb E\log M_n\ge n/2500,\qquad
  \liminf_{n\to\infty}\frac{\log M_n}{n}\ge\frac1{2500}
  \quad\text{almost surely}.
$$
On the same probability-one event, for every real $s>0$ the average of the $s$-th powers over the first $N$ rows has lower exponential rate at least $s/2500$ per row. Its expectation has the same lower bound on its rate. The argument below covers $39/100\le p\le1/2$. For $p\ge1/2$, the previously proved increasing lower rate is at least its fair-coin value $1/15$. The original question concerns expected first moments for all positive biases. [Previous log-growth proof](log-mass.md) · [Original question](https://mathoverflow.net/questions/479618)

## Two conditional estimates

Zero-pad a nonzero finite parent row $x$. Write $M=\sum x_i$, $T=\tfrac12\sum|x_i-x_{i-1}|$, $t=T/M$, and $b_i=\min(x_{i-1},x_i)$. The sum of the positive increments is $T$, so $0<t\le1$, $b_i\le T$ and $\sum b_i=M-T$. If $H_i$ are the fresh independent head indicators, the next mass is $M'=2T+2\sum b_i H_i$. Write $q=1-p$.

First hold $t$ fixed and put $w_i=b_i/M$. Among lists of weights in $[0,t]$ with sum $1-t$, the conditional expectation of $\log(M'/M)$ is minimized by a list with at most one weight strictly between zero and $t$. To see this, condition on all but two coins. Redistribute their weights to the endpoints of the allowed interval while preserving their sum. Only the two mixed outcomes change. With the factor two removed and with offset $a>0$, the sum of their logs is $\log((a+x)(a+y))$. Its argument is $a^2+a(x+y)+xy$, which decreases when the weights move farther apart. Both mixed outcomes have probability $pq$. Repetition removes at least one interior weight at each transfer. [Lean proof of the transfer](lean/PascalLogShape.lean)

Put
$$
  L_k(p)=\mathbb E\log\!\left(\frac{2(1+\operatorname{Bin}(k,p))}{k+1}\right).
$$
On $1/(k+2)\le t\le1/(k+1)$, the extremal list has $k$ weights $t$ and one weight $1-(k+1)t$, allowing extra zero weights. Given $j$ ordinary heads and an exceptional coin $h\in\{0,1\}$, the mass ratio is
$$
  2\big[t(1+j)+(1-(k+1)t)h\big].
$$
This is affine in $t$. Concavity of the logarithm bounds the conditional expected log from below by the chord joining $L_{k+1}(p)$ to $L_k(p)$ on this interval. Each $L_k$ is increasing in $p$ by coupling. For small $t$ we use the uniform lower bound $\log(2p)$, which follows from $\mathbb E[2pM/M'\mid x]\le1$ and Jensen's inequality. [Reciprocal bound](log-mass.md)

Next let $t'=T'/M'$ be the child's normalized variation. Consider one pair of adjacent children with low and high outputs $l,L$ and $r,R$. Condition on one chosen head and one chosen tail. The conditional mean of the full mass then increases over its unconditional mean by at most $2qT$, because the chosen head contributes an extra $2qb_i$ and the chosen tail removes $2pb_j$. Hence its conditional mean is at most $2M(p+2qt)$. Jensen's inequality gives a conditional mean reciprocal at least $1/[2M(p+2qt)]$. The numerator of this pair's absolute difference is fixed by the two chosen coins.

Sum the two mixed contributions. Their numerator sum satisfies $|L-r|+|l-R|\ge(L-l)+(R-r)$. Sum over adjacent child pairs, including the zero boundary. Each width $2b_i$ occurs twice. Dividing by two to obtain $T'$ gives
$$
       \mathbb E[t'\mid x]\ge \frac{pq(1-t)}{p+2qt}.
$$
The zero pads may be given independent dummy coins with zero width. [Finite reciprocal and gap inequalities](lean/PascalLogShape.lean)

## Exact scalar certificate

Set $c=319/500$ and $d=1/2500$. Divide $[39/100,1/2]$ into 220 intervals $[p_0,p_1]$ of width $1/2000$. Let $A(t)$ denote the chord at $p_0$ for each of the 20 intervals with $k=0,\ldots,19$, and $\log(2p_0)$ for $0\le t\le1/21$. For each rectangle the certificate checks
$$
  (A(t)-ct-d)(p_1+2(1-p_0)t)+c\,p_0(1-p_0)(1-t)>0.
$$
Replacing each logarithmic endpoint value by a rational lower bound gives a quadratic with rational coefficients. The checker first interpolates the lower endpoint values, so the resulting chord remains a lower bound over the whole shape interval. It tests both endpoints and any interior minimum. Since $p(1-p)$ is increasing up to $1/2$, and $p+2(1-p)t\le p_1+2(1-p_0)t$, the verified inequality implies
$$
 \mathbb E[\log(M'/M)+c(t'-t)\mid x]\ge d.
$$

Run `python3 log_shape_certificate.py` to reproduce all 4,620 positive minima. It uses integer and rational arithmetic only. For each logarithm it takes 72 terms of the atanh series at $v=(x-1)/(x+1)$, bounds the remaining absolute error by $2|v|^{145}/[145(1-v^2)]$ when the omitted tail is negative, and rounds down to a multiple of $10^{-10}$. The smallest cleared-denominator margin exceeds $7133/25000000$. [Certificate](log_shape_certificate.py)

## From drift to almost-sure growth

The compensated process $Z_n=\log M_n+c t_n$ has conditional expected increment at least $d$. Since $t_0=1\ge t_n$ and $M_0=1$, summation gives $\mathbb E\log M_n\ge nd$. Also $2/(n+1)\le M_{n+1}/M_n\le2$, because $T_n\ge\max_j x_j\ge M_n/(n+1)$. The centered increments are consequently bounded by a constant times $1+\log(n+1)$. Their second moments divided by $(n+1)^2$ are summable. The corresponding weighted martingale converges almost surely, and Kronecker's lemma gives a centered sum $o(n)$. The compensation is bounded, proving the lower growth rate. [Martingale argument](log-mass.md)

Row $N-1$ has an entry at least $M_{N-1}/N$, so its contribution already gives the asserted lower rate for every positive power. Taking expectations, Jensen's inequality gives $\mathbb E M_{N-1}^s\ge\exp(s\,\mathbb E\log M_{N-1})$.
