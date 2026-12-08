# Squarefree quartic sums among all positive pairs

In the full positive box 1≤x,y≤H, the fraction for which x⁴+y⁴ is squarefree tends to

$$
\frac{6}{\pi^2}\prod_{p\equiv1\pmod8}\left(1-\frac4{p(p+1)}\right).
$$

The factors run over primes. Exact directed arithmetic encloses this limit strictly between **0.5967779 and 0.5967804**. [Full-box theorem](UnconditionalSquarefreeQuartics.lean) · [Numerical checker](verify_unconditional_squarefree.py)

A common prime divisor of x and y has its fourth power dividing the sum. Thus every squarefree value already comes from a coprime pair. The fraction of squarefree sums in the full box is the product of the primitive fraction and the conditional squarefree fraction. The proof derives the primitive fraction 6/π² by a finite prime sieve, an error of at most 1/B from large common divisors, and the Euler product for the sum of the reciprocal squares. [Primitive sieve and Euler product](PrimitiveBoxEulerProduct.lean) · [Conditional density](PrimitiveSquarefreeQuartics.md)

The numerical check uses integer rounding of the 19,552 nontrivial conditional factors through one million, the 4/B error bound, and the twenty-decimal rational bounds for π from mathlib.

