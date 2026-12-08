# The distribution of prime factors of exponent one

Choose a finite set $S$ of distinct primes congruent to 1 modulo 8. Put $M=\prod_{p\in S}p^2$ and choose $x,y$ independently and uniformly from $0,\ldots,M-1$. Let $X$ count the primes $p\in S$ dividing $x^4+y^4$ exactly once. Lean proves its exact probability generating polynomial
$$
\mathbb E[t^X]=\prod_{p\in S}(1-\delta_p+\delta_p t),\qquad
\delta_p=\frac{4(p-1)^2}{p^3}.
$$
Each prime contributes an independent Bernoulli variable. In particular, the same result counts any specified combination of present and absent prime factors. [Pattern census](QuarticPrimePatterns.lean) · [Polynomial identity](QuarticSingletonDistribution.lean)

There are $4p(p-1)^2$ successful pairs modulo $p^2$ among $p^4$ pairs. Chinese remaindering identifies pairs modulo $M$ with independent choices of their local pairs. Differentiating the product and evaluating at 1 gives the mean and variance of the actual residue-pair count. [Normalisation and derivatives](QuarticBernoulliMoments.lean) · [Exact finite averages](QuarticPeriodMoments.lean)

$$
\mu=\sum_{p\in S}\delta_p,\qquad
\operatorname{Var}(X)=\sum_{p\in S}\delta_p(1-\delta_p).
$$

For nonempty $S$, the proportion with $X\le\mu/2$ is at most $4/\mu$. The mean can be made arbitrarily large even when all chosen primes must exceed a prescribed cutoff. The polynomial and the moments describe complete residue periods. [Concentration bound](QuarticPeriodConcentration.lean) · [Earlier result on growing boxes](QuarticSingletonPrimes.md)

The independent check enumerates local fourth-power residues for eight primes through 193, constructs all 255 nonempty distributions on subsets of those primes, verifies both moments as exact fractions, and checks 1,500 individual CRT pairs. [Reproduction script](verify_quartic_period_moments.py)

