# Prime factors of multiplicity one among coprime pairs

Take a uniformly chosen ordered pair of positive coprime integers in the square from 1 to H. For any fixed finite list of distinct primes congruent to 1 modulo 8, the indicators that a prime divides the sum of the two fourth powers exactly once become independent as H tends to infinity. At prime p the limiting probability is

$$\frac{4(p-1)}{p(p+1)}.$$

For example the limit at 17 is 32/153. The theorem gives the probability of any prescribed pattern by multiplying the corresponding success or failure probabilities. [Lean statement](QuarticCoprimeLocalRates.lean)

There are p⁴−p² residue pairs modulo p² where p does not divide both entries. Exactly 4p(p−1)² of them give a prime factor of multiplicity one. The Chinese remainder theorem combines this census with a finite list of additional coprimality tests. Each additional prime contributes the same factor to the numerator and denominator. [Local count](QuarticPrimitiveLocalLaw.lean) · [Joint count](QuarticPrimitivePatterns.lean) · [Cancellation](PrimitivePatternFactors.lean)

To pass to positive coprime pairs in the entire box, first test all primes up to B. Any pair that passes those tests and has a common factor has gcd greater than B. At most H²/B pairs in the square have gcd greater than B. The denominator contains at least H²/4 positive coprime pairs. Those two estimates let B grow independently of the box limit. [Uniform tail bound](QuarticGcdTail.lean) · [Positive box limit](PositivePeriodicBoxLaw.lean) · [Limit argument](PrimitiveSieveApproximation.lean) · [Pattern theorem](QuarticCoprimePatternLaw.lean)

The independent integer check enumerates quartic residues at eight primes, recombines local outcomes by the Chinese remainder theorem, and checks the gcd bound on positive squares through H=95. [Verification script](verify_coprime_quartic_law.py)

