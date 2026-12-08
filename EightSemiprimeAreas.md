# Eight noncongruent areas and the remaining 92 parameters

For each of the eight values of `b` below, **no rational right triangle has area `2b`**. The project checker accepted the [proof of the eight cases](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2-verdict.json) and the [reduction using them](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H2.R1.H1.R1-verdict.json).

| b | Factorization |
|---:|---|
| 697 | 17 × 41 |
| 1241 | 17 × 73 |
| 3961 | 17 × 233 |
| 3977 | 41 × 97 |
| 5321 | 17 × 313 |
| 7913 | 41 × 193 |
| 8249 | 73 × 113 |
| 8857 | 17 × 521 |

In primitive half-angle coordinates the four coprime numbers `u, v, v−u, v+u` can be written as four squares multiplied by weights whose product is `2b`. The three prime factors of `2b` have 64 possible assignments to the four slots. Checking square classes modulo eight and modulo the smaller odd prime leaves four assignments. In each, the two odd primes occur in the same slot and the factor two occurs in the first slot. [Local tests](FiniteDiagonalWeights.lean) · [Independent enumeration](verify_eight_semiprimes.py)

If both odd primes are in the first slot, the principal descent produces a smaller denominator. Two other positions give an obstruction modulo sixteen. In the remaining position, the negative quartic with two odd parameters has two coprime factors congruent to seven modulo eight. Every positive divisor of `b` is one modulo eight, so their squarefree parts cannot realize that split. This extends the applicable steps of the [prime descent](PrimeNineDescent.md). [General semiprime obstruction](SemiprimeDiagonalPruning.lean) · [Eight applications](EightSemiprimeAreas.lean)

Combining these eight cases with the 151 prime cases gives an exact equivalence for the original auxiliary even Tunnell statement. It holds if and only if none of the [92 listed parameters](RemainingTunnellAreas.lean) is represented. There are 87 primes and five semiprimes. The five semiprimes are 1649, 3281, 6001, 6953 and 9673.

