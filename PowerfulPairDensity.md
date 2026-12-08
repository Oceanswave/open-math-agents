# Powerful sums of two fourth powers have density zero among pairs

For a positive integer $H$, choose $x$ and $y$ independently from $0,\ldots,H-1$. The probability that $x^4+y^4$ is powerful tends to zero as $H$ tends to infinity. The count includes ordered pairs, axes and pairs with a common factor. The Lean theorem uses the original problem's definition of a powerful integer. [Statement and proof](QuarticBoxDensity.lean)

For each prime $p\equiv1\bmod8$, exactly $4p(p-1)^2$ pairs modulo $p^2$ have $p$ dividing their sum of fourth powers exactly once. Each of those pairs is excluded. Congruences for distinct primes combine by the Chinese remainder theorem, so for any finite set $S$ of these primes the proportion passing all its tests is exactly

$$\prod_{p\in S}\left(1-\frac{4(p-1)^2}{p^3}\right).$$

This product is at most $1/(1+\sum_{p\in S}1/p)$. The sum of reciprocal primes in this class diverges. The proof obtains this divergence from the analytic lower bound for the von Mangoldt series in the residue class, using dominated convergence and the summability of the higher prime powers. [Exact sieve count](PowerfulQuarticSieve.lean) · [Finite inequalities](QuarticSieveFractions.lean) · [Divergence proof](SplitPrimeReciprocals.lean)

Write $M=\prod_{p\in S}p^2$. For $H\ge M$, each coordinate modulo $M$ occurs at most $\lfloor H/M\rfloor+1$ times in the box. This bounds the powerful proportion by $4/(1+\sum_{p\in S}1/p)$ uniformly in $H\ge M$. Taking a sufficiently large finite set before taking $H$ to infinity proves the limit. The independent verifier enumerates fourth-power residues for each split prime below 1000 and checks the finite-box inequalities. [Integer verifier](verify_quartic_density.py)

The previously verified minimum among coprime positive representations is $427511122^4+1322049209^4$. [Minimum theorem](MO191889Verified.lean)

