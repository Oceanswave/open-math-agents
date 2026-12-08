# The squarefree density of primitive quartic sums

Among ordered positive coprime pairs with x,y≤H, the fraction for which x⁴+y⁴ is squarefree tends to

$$
\prod_{p\equiv1\pmod8}\left(1-\frac{4}{p(p+1)}\right),
$$

where p runs over primes. Lean proves the limit, the lower bound 3/4, and an effective error estimate. If D(B) is the product through B≥1 and D is the density, then D(B)−4/B≤D≤D(B). At B=1,000,000 independent integer arithmetic encloses D strictly between **0.9816603 and 0.9816644**. [Density theorem](PrimitiveSquarefreeQuartics.lean) · [Truncation bound](SquarefreeDensityError.lean) · [Integer check](verify_squarefree_density.py)

For p≡1 modulo 8, the congruence x⁴+y⁴≡0 modulo p² has four primitive projective directions. Among primitive residue pairs at this modulus, the excluded fraction is 4/[p(p+1)]. At every other prime the excluded fraction is zero. Applying conditional equidistribution and the Chinese remainder theorem gives the finite product. [Local and finite products](QuarticSquarefreeLocal.lean)

The large-prime-square estimate bounds the upper limiting error between the finite sieve and the squarefree event by 16/B. This proves that the infinite product is the actual box density. A separate estimate on the Euler product gives the stronger effective 4/B truncation error for its limiting value. The numerical verifier exhausts the primitive residue census at eight small primes and accumulates 19,552 nontrivial factors with integer rounding in both directions. [Large-square estimate](QuarticSquareTailLimit.lean) · [Product convergence](QuarticSquarefreeProducts.lean)

