# Almost-sure exponential growth of row mass

Let $M_n$ be the sum of row $n$ of the randomized Pascal triangle, with the singleton seed at $n=0$. Every interior site independently takes a sum with probability $p$ and an absolute difference otherwise. For each fixed $0<p\le1$, put

$$g(p)=\log(2p)+\frac{p(1-p)^2}{(1+p)(1+p(1-p))}.$$

**Theorem.** Almost surely $\liminf_{n\to\infty} n^{-1}\log M_n\ge g(p)$. Also $\mathbb E\log M_n\ge ng(p)$ at every depth. At the fair coin $g(1/2)=1/15$. The function is strictly increasing on $(0,1]$, has a unique zero near $0.4649090281$, and exceeds $1/10000$ throughout $[93/200,1]$.

Consequently, whenever $g(p)>0$, the prefix average of the $s$-th powers grows exponentially almost surely for **every real $s>0$**, on the same probability-one event. Its lower logarithmic rate per row is at least $s g(p)$, and its expectation satisfies the same lower rate. The ordinary first-moment question at smaller biases has a separate [four-site certificate](four-sites/balanced-row.md). The all-positive-bias conjecture remains open. [Original question](https://mathoverflow.net/questions/479618)

## A one-row reciprocal estimate

Fix a nonzero finite nonnegative row $x$, padded by zeros. Write $M=\sum x_j$, $V=\sum|x_j-x_{j-1}|$, $T=V/2$, and $t=T/M$. The sum of the positive increments along the row equals $T$, so every entry is at most $T$. Put $b_j=\min(x_{j-1},x_j)$. Then $0\le b_j\le T$, $\sum b_j=M-T$, and $0<t\le1$. If $H_j$ are the fresh independent Bernoulli indicators, the next mass and its ratio are

$$ M'=2\left(T+\sum_j b_j H_j\right),\qquad R=M'/M\le2. $$

Normalize the weights by $w_j=b_j/T$ and write $W=\sum w_j$, so $1+W=1/t$. For $u\in[0,1]$, concavity of the power $z\mapsto z^{w_j}$ gives $1-p+p u^{w_j}\le(1-p+pu)^{w_j}$. Integration of each of the finitely many coin outcomes yields

$$
\mathbb E\frac{2p}{R}
 =p(1+W)\int_0^1\prod_j(1-p+pu^{w_j})\,du
 \le p(1+W)\int_0^1(1-p+pu)^W\,du
 =1-(1-p)^{1+W}\le1.
$$

For $0<z\le1/p$ the following scalar inequality also holds:

$$ (1+p)\log z\ \ge\ p(z-1)+1-z^{-1}. $$

The difference has value zero at one and derivative $(z-1)(1-pz)/z^2$. Apply it to $z=R/(2p)$. The inverse estimate controls the last term, and $\mathbb E R=2p+2(1-p)t$. Therefore

$$ \mathbb E[\log R\mid x]\ge\log(2p)+\frac{1-p}{1+p}t. $$

## Paying for variation across successive rows

For adjacent children with possible values $(u,U)$ and $(v,V)$, their two opposite coin outcomes contribute $p(1-p)(|U-v|+|u-V|)$ to their expected separation. This is at least $p(1-p)((U-u)+(V-v))$. On summing across child pairs, each child range $2 b_j$ appears twice. Thus $\mathbb E[V'\mid x]\ge4p(1-p)(M-T)$. This mass/variation inequality also appears in Jandhyala's expected-mass argument. [Jandhyala's proof](https://vamshij.com/research/randomized-pascal-triangle/)

Since $M'\le2M$, the next normalized variation obeys $\mathbb E[t'\mid x]\ge p(1-p)(1-t)$. Choose $c=(1-p)/((1+p)(1+p(1-p)))$. Adding $c(t'-t)$ to the log increment cancels the $t$ coefficient in the two lower bounds. The process $Z_n=\log M_n+c t_n$ has conditional expected increment at least $g(p)$. Since $t_0=1$ and $t_n\le1$, summation gives the finite-depth expectation bound.

To verify the bias range, the numerator of $g'(p)$ over the positive denominator $p(1+p)^2(1+p(1-p))^2$ is

$$p^4((p-1)^2+1)+p(5-3p^2)+1>0.$$

The cubic Taylor lower bound for $\exp(7265/100000)$ exceeds $100/93$. Hence $\log(93/100)>-7265/100000$, and exact rational substitution gives $g(93/200)>1/10000$.

## Passing from drift to a single realization

Subtract the conditional expectation from each increment of $Z_n$, and denote the sum of the first $n$ centered increments by $D_n$. A row at time $n$ has $n+1$ sites and maximum at least $M_n/(n+1)$. Since $M_{n+1}\ge2T_n$, the mass ratio lies between $2/(n+1)$ and $2$. Each centered increment is bounded in absolute value by $C\log(n+2)$ for a fixed constant $C$. Centered increments at different times are orthogonal by conditional expectation. Thus $\mathbb E D_n^2\le C^2 n\log^2(n+2)$.

At the square times $n=k^2$, Chebyshev's inequality gives a summable bound for $\Pr(|D_{k^2}|>\epsilon k^2)$ for each $\epsilon>0$. Borel–Cantelli gives $D_{k^2}/k^2\to0$ almost surely, taking a countable sequence of positive $\epsilon$ tending to zero. Between consecutive squares, at most $2k+1$ centered increments contribute a total of $O(k\log k)$. Therefore $D_n/n\to0$ almost surely. Summing the conditional drift and using $0\le t_n\le1$ gives the claimed lower logarithmic rate.

For any real $s>0$, row $n$ contains an entry whose $s$-th power is at least $(M_n/(n+1))^s$. The prefix through that row has $(n+1)(n+2)/2$ entries. These polynomial factors disappear after taking $n^{-1}\log$. For expectations, Jensen gives $\mathbb E M_n^s\ge \exp(s\,\mathbb E\log M_n)\ge \exp(sn g(p))$ at each depth.

[PascalReciprocal.lean](lean/PascalReciprocal.lean) checks the Bernoulli reciprocal integral, conditional expected logarithm, admissibility of the weights from a finite row, expected variation bound, compensated drift, finite-depth accumulation and explicit rate arithmetic. The argument from centered increments to the almost-sure conclusion is given above.
