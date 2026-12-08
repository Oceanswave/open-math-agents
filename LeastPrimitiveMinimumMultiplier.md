# The next primitive multiple of the MO 191889 minimum

Let M = 3088257489493360278725196965477359217. The smallest integer t > 1 for which Mt is a sum of two coprime positive fourth powers is

    t = 858813503643924871898517336921121
      = 35281 · 1738609 · 172381897 · 81220264445017.

The unique unordered pair at this multiplier is **201265570107674 and 226935841296489503**. All four factors of t are distinct primes coprime to M. The minimality proof ranges over every primitive multiple, including those with nonsquarefree multipliers.

## Certificate

For every candidate x⁴+y⁴ ≤ Mt, both coordinates are at most H = 226935841296524603. Since x and y are coprime, divisibility by M makes x congruent to r y for a fourth root r of −1 modulo M. Each of the three prime powers in M admits four roots. Combining them gives 64 possibilities.

For each root the certificate supplies a short direction (a,c) satisfying a ≡ ±r c modulo M, with H(a+c) < M. The positive determinant or sum that could distinguish the two directions has absolute value less than M. Divisibility by M therefore rules out the opposing signs and forces xc = ya. Coprimality now fixes x and y by dividing (a,c) by its gcd. There are 28 oriented entries. After the height and quartic bounds are applied, the only unordered pairs left are the original minimum pair and the pair displayed above.

[Minimality and uniqueness](LeastPrimitiveMinimumMultiplier.lean) · [Complete modular and direction certificate](MinimumMultiplierDirections.lean) · [Prime certificates and equality](MinimumMultiplierFactors.lean) · [Independent root lifting and arithmetic](verify_least_primitive_multiplier.py)

