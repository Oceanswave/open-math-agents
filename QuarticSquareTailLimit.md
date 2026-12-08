# Large prime-square divisors of primitive quartic sums

Let \(E(B,H)\) count ordered positive coprime pairs \(x,y\le H\) for which some prime \(p>B\) satisfies \(p^2\mid x^4+y^4\). For all positive \(B,H\),
\[
 E(B,H)\le \frac{4H^2}{B}+4H\pi(H)+4\pi(2H^2).
\]
In particular for fixed \(B\) the upper limiting proportion among coprime pairs is at most \(16/B\). This controls primes that grow with the size of the box, which finite-modulus equidistribution alone does not address. [Finite count](QuarticLargeSquareBound.lean) · [Limiting estimate](QuarticSquareTailLimit.lean)

Every successful primitive pair determines a root of \(r^4=-1\bmod p^2\) through \(x\equiv ry\bmod p^2\). There are at most four directions. For \(p\le H\), fixing \(y\) and a direction gives at most \(\lfloor H/p^2\rfloor+1\) choices of \(x\). For \(p>H\), two primitive pairs on the same direction would have a determinant divisible by \(p^2>H^2\). Their determinant must vanish, and coprimality and positivity then make them the same pair. The number of successful pairs is therefore at most four in this range. Finally \(p^2\le 2H^4\) bounds the primes that can appear. [Direction argument](PrimitiveQuarticBoxDirections.lean) · [Prime-square estimates](QuarticPrimeSquareTails.lean)

The independent check exhausts the coprime pairs in seven boxes through side length 45, tests their residue directions and large-prime uniqueness, and verifies the total inequality at seven cutoffs per box. [Integer verifier](verify_quartic_square_tail.py)

