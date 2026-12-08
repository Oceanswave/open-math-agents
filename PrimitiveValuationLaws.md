# Divisibility and exact valuations on coprime pairs

Choose an ordered positive coprime pair (x,y) uniformly from the square [1,H]². For every fixed positive integer M, the limiting probability as H tends to infinity that M divides x⁴+y⁴ is the product over the prime powers pᵉ exactly dividing M of
$$\frac{r(p,e)}{p^{e-1}(p+1)}.$$
Here r(p,e) is 4 for odd primes congruent to 1 modulo 8, 1 for p=2 and e=1, and 0 in every other case. For M=1 the product is 1. For example, divisibility by 2 has probability 1/3 and divisibility by 4 has probability 0. [Modulus theorem](PrimitiveValuationLaws.lean) · [Local computation and multiplicativity](QuarticPrimePowerDensities.lean)

For p congruent to 1 modulo 8 and e at least 1 the limiting probability of **exactly** e factors of p is 4(p−1)/(pᵉ(p+1)). This follows by taking the difference of the densities at pᵉ and pᵉ⁺¹. The same difference using r(p,e) covers every prime. [Exact valuation theorem](PrimitiveValuationLaws.lean)

The proof also gives equidistribution for **every** periodic condition on positive coprime pairs. The limiting fraction of pairs satisfying an event modulo M is its fraction among the residue pairs modulo M for which no prime dividing M divides both coordinates. Thus every admissible individual residue pair occurs with the same limiting frequency. [Equidistribution theorem](CoprimeResidueEquidistribution.lean)

For the quartic event, a primitive solution modulo M has an invertible second coordinate, and its ratio of coordinates is a fourth root of −1. There are φ(M) choices of the second coordinate per root. At pᵉ the number of admissible residue pairs is p²ᵉ−p²⁽ᵉ⁻¹⁾. [Counts and bijections](PrimitiveQuarticModulus.lean)

An independent integer program counts primitive pairs at 165 moduli, checks root lifting by direct enumeration at prime powers, and verifies the exact valuation differences. [Verification script](verify_primitive_valuation_laws.py)

