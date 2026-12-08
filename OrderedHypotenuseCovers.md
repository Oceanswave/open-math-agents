# A quartic test for each factorization of twice the area parameter

For the even Tunnell step of MO 191889, the remaining area parameters are the 251 values of `b` listed in [the parameter census](height-rows.json). Write `e f = 2b` with `e ≤ f`. The step is equivalent to showing that none of the integers

```
(e r² + f s²)² + 4 e f r² s²
```

is a square for positive integers `r,s` with `rs > 256`. There are 528 choices of the pair `(e,f)` across the census. Each of the 238 primes contributes two, and each of the 13 squarefree semiprimes contributes four.

To see how the test arises, represent the rational triangle by three squares in arithmetic progression with common difference `2b x²`. Write the squares in increasing order as `z²,y²,w²` and take `gcd(y,x)=1`. Parity forces `x` even and all three square roots odd. The integers `(y−z)/2` and `(y+z)/2` are coprime with product `2b(x/2)²`. Splitting off their square parts gives `e r²` and `f s²`, up to swapping the factors. Substitution gives the displayed expression for `w²` and `x=2rs`. Conversely any positive solution of the quartic gives a rational right triangle of area `2b`. This direction permits arbitrary positive `r,s`.

Lean excluded every case with `rs ≤ 256`. An [independent Python check](verify_hypotenuse_denominators.py) enumerates the factors in both orders and performs 1,548,096 integer square-root tests. In particular the denominator `x` of the reduced half-hypotenuse exceeds 512.

The formal [equivalence for the full census](AllHypotenuseCovers.lean) uses the [primitive progression](PrimitiveHypotenuseCover.lean), [coprime factorization](FactoredHypotenuseSearch.lean) and [converse](TwoIsogenyQuartics.lean). The [native project files and exact checker verdicts](project-even-tunnell) include reductions for the prime and semiprime branches and terminal proofs of both bounded-product cases. The unbounded cases are open in these reductions. The original minimum in MO 191889 has a separate proof.

