# The prime valuations of the minimum among coprime inputs

Let $N=x^4+y^4$. Among ordered coprime positive pairs $1\le x,y\le H$, the fraction for which $N$ has exact valuations 3 at 17, 2 at 73,993,169 and 2 at 338,837,713 tends, as $H\to\infty$, to

\[
\frac{1069724831946735616}{58070844716315516932247547461185511797373184983342595}.
\]

These are the valuations of the minimum in MathOverflow 191889. The event allows unrestricted valuations at every other prime. [Exact rate and limit](MinimumPrimitiveProfile.lean) · [Valuations of the represented minimum](MinimumValuationProfile.lean)

For two arbitrary periodic conditions on the pair of coordinates with coprime periods, the limiting probabilities conditional on coprimality multiply. The Chinese remainder theorem splits both the favorable residue count and the population primitive at the period's prime factors. Combining this identity with the exact valuation law gives the fraction above as the product of \(4(p-1)/(p^e(p+1))\) over the three prescribed prime powers. [Product theorem](CoprimePatternProduct.lean) · [Single-prime law](PrimitiveValuationLaws.lean)

The independent check also divides the previously certified unrestricted residue count by the primitive residue population. Each specified valuation is less than four, so any successful residue pair already satisfies the required local coprimality at each of these primes. It also checks the valuation of the numerical minimum and enumerates 20 smaller products with different periodic conditions. [Integer verifier](verify_minimum_primitive_profile.py)

