# Most quartic sums have many prime divisors of exponent one

Fix any integers $k,B\ge0$. For a pair $(x,y)$ let $N_B(x,y)$ count the distinct primes $p>B$ with $p\equiv1\bmod8$ such that $p$ divides $x^4+y^4$ exactly once. Then the fraction of pairs with $N_B(x,y)<k$ tends to zero in **both** of these probability spaces as $H\to\infty$.

- All ordered pairs $0\le x,y<H$.
- Uniformly chosen positive coprime ordered pairs $1\le x,y\le H$.

In particular, the number of such prime divisors tends to infinity in probability. The theorem counts the actual finite set of prime factors of each integer. [Cardinality statement and proof](QuarticSingletonCount.lean)

The proof first chooses a finite set of split primes above $B$ for which the chance of missing every exponent-one event is small. It then applies the induction hypothesis with the cutoff above every prime in the selected set. Meeting one event in that set and finding another $k$ distinct qualifying primes beyond it gives $k+1$. This proof uses independence only for the exact finite congruence count within the selected set. A union bound handles the two failure events. Divergence of the reciprocal prime sum holds after every finite cutoff. [Tail sieve and finite-box bound](QuarticSieveTails.lean) · [Induction over the number of primes](QuarticSingletonPrimes.lean)

For the conditional distribution, positive coprime pairs occupy at least one quarter of the square. Any set of pairs of density zero consequently has conditional density zero among them. [Conditioning theorem](PrimitiveSingletonPrimes.lean) · [Elementary denominator bound](PositiveCoprimeBoxes.lean) · [Independent finite checks](verify_quartic_singletons.py)

