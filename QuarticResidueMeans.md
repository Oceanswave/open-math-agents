# The mean prime exponent in a sum of two fourth powers

Take independent uniform residues $x,y$ modulo $p^n$. Count how many of $p,p^2,\ldots,p^n$ divide $x^4+y^4$. This also gives the origin a finite count of $n$. The mean tends to

| Prime | Limiting mean |
| --- | --- |
| $p=2$ | $5/3$ |
| $p\equiv1\pmod 8$ | $4/(p-1)$ |
| Other odd primes | $4/(p^2-1)$ |

For example, the prime 17 in the minimum powerful sum has mean exponent $1/4$ across uniform residue pairs. [Exact finite average](QuarticResidueMean.lean) · [Limits](QuarticExpectedValue.lean)

## Finite precision

Write $M_n$ for the mean and $q=1/p$. For an odd prime put $c=4$ if $p\equiv1\pmod8$ and $c=0$ otherwise. At every multiple of four digits of prime-adic precision,

$$
M_{4h}=\frac{1-q^{2h}}{1-q^2}\left(4q^2+cq-cq^{2h+3}\right).
$$

For $p=2$ this becomes $M_{4h}=\tfrac53(1-4^{-h})$. At other precisions the recurrences are $M_{n+4}=q^2(4+M_n)+cq(1-q^{n+4})$ for an odd prime and $M_{n+4}=(5+M_n)/4$ for two. [Recurrences](QuarticSurvival.lean)

To compute the mean, sum the probability of divisibility by each power through $p^n$. Every solution modulo $p^k$ lifts to exactly $p^{2(n-k)}$ ordered pairs modulo $p^n$ satisfying the same divisibility test. Splitting off the pairs with both entries divisible by $p$ gives the recurrence. Monotonicity puts every intermediate mean between the means at its adjacent multiples of four. The independent checker enumerates small residue boxes and compares exact rational means at 80 precisions for each of 48 primes. [Verification](verify_quartic_mean.py)

