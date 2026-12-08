# First returns of odd dyadics in the lower fixed-point interval

Let \(F\) be Minkowski's question-mark function, \(y=J/2^n\) in \((5/12,3/7)\) with \(J\) odd, and \(S=2^n|F(y)-y|\). If a reversed Farey edge exists, some such \(y\) satisfies
\[
                     n>11{,}432{,}464,\qquad S<1/128 .
\]
Therefore a proof of \(S\ge1/128\) at all remaining exponents would settle the five-fixed-points conjecture together with the written exclusion of fixed contacts. A single dyadic below the threshold is a necessary condition for a reversal. Its existence alone would leave the count undecided. [Lean implication](FiniteDyadicStepCensus.lean) · [Conditional count](SevenDigitGapCriterion.lean) · [Fixed-contact proof](NoFixedContact.md)

## Exact finite census

For every \(n\le11{,}432{,}464\), precisely five reduced dyadics in the seed move by less than one unit of their starting grid on the first iteration. Their normalized displacements and the first iterate \(k\) with \(2^n|F^k(y)-y|>1\) are as follows.

| \(J\) | \(n\) | \(2^n\lvert F(y)-y\rvert\) | First escape \(k\) |
| ---: | ---: | ---: | ---: |
| 27 | 6 | \(1/8\) | 3 |
| 431 | 10 | \(65529/65536\) | 2 |
| 861 | 11 | \(257/512\) | 2 |
| 13775 | 15 | \(131029/131072\) | 2 |
| 55099 | 17 | \(58720257/67108864\) | 2 |

Every other reduced dyadic in this range escapes on its first iterate. The minimum of \(S\) is \(1/8\), attained only at \(27/64\). For this point \(F(y)=217/512\), \(F^2(y)=7079/16384\), and its second displacement in original grid units is \(167/256\). Lean checks the census, the exact exceptional values, and every first escape time. [Census](FiniteDyadicStepCensus.lean) · [Escape times](SharpDyadicEscape.lean)

## Why a reversal requires seven extra binary places

An earliest reversed edge supplies a reduced fraction \(x=p/q\) in the seed with \(8q^2|F(x)-x|<1\). At its birth in the Farey mesh write \(F(x)=J/2^n=y\), with \(J\) odd. Distinct rationals of denominators \(q\) and \(2^n\) differ by at least \(1/(2^n q)\), so \(2^n>8q\). The distances from \(x\) to the seed boundaries are at least \(1/(12q)\) and \(1/(7q)\), respectively, keeping \(y\) inside the seed.

If \(b,d\) are the two neighboring denominators at birth, both are at most \(q\). Seven subdivisions retaining \(x\) leave the adjacent vertices at distances \(1/[q(b+7q)]\) and \(1/[q(d+7q)]\) from \(x\). Both distances are at least \(1/(8q^2)\). Consequently \(y\) lies strictly between these new vertices. Their images under \(F\) are \(y\pm2^{-n-7}\), which proves the strict first-step bound. [Rational witness](EighthRationalSeparation.md) · [Strict fan estimate](MeshFanFlatness.lean) · [Dyadic witness](DyadicSevenDigitReturn.lean)

There is a short integer test at each odd dyadic. At its birth vertex \(p/q\), put \(E=Jq-2^np\). The two neighboring denominators on the left and right are \(b,d\). For any \(t\ge0\),
\[
 |F(y)-y|<2^{-n-t}
 \quad\Longleftrightarrow\quad
 -2^n<(b+tq)E\ \text{ and }\ (d+tq)E<2^n .
\]
The equivalence uses the unit determinants with the two neighboring fractions. In particular \(t=7\) uses the one birth row and a fixed number of integer operations after its vertices have been computed. The project checker accepted the corresponding fixed-depth reduction, the signed inequality for birth vertices, and the induction extending the lower bound to inherited vertices. [Integer equivalence](SevenDigitGapCriterion.lean) · [Project files and verdicts](project-seven-digit-return)

## How the finite check covers every numerator

If \(|F(y)-y|<2^{-n}\), take the Farey interval of any depth \(h\le n\) containing \(y\), with matched dyadic interval indexed by \(i\). Its ordinate interval contains \(F(y)\). Both dyadic endpoints and \(y\) are multiples of \(2^{-n}\). Moving by less than that distance cannot put \(y\) strictly outside the ordinate interval. Thus the same point \(y\) belongs to both intervals. The argument holds at dyadic boundaries. [Integer grid lemma](DyadicStepLocalization.lean)

The depth-12 seed test confines the index to 1721; depth 16 confines it to 27549 for all these possible returns with \(n\ge16\). At each subsequent certified depth \(h\) there is only one Farey interval that can still contain \(y\) together with its matched dyadic interval. When the two Farey endpoints lie strictly inside a single dyadic cell of depth \(H\), that open cell contains no dyadic of denominator \(2^n\) for \(h\le n\le H\). The 132 recorded depths from 18 to ten million, followed by the endpoint comparison at 11,432,464, cover the whole range. At depths below 18 one enumerates the intersecting cells recursively and checks which of their two dyadic endpoints can lie in their Farey interval. [Seed restriction](DyadicSeedLocalization.lean) · [Last interval](DyadicStepThrough11432464.lean) · [Small-depth table](SmallDyadicReturns.lean)

Finally a reduced \(J/2^n\) in the seed cannot have \(S=1\). If it did, \(F(y)\) would be another dyadic in the original grid. Its Farey preimage would have reduced denominator \(2^n\) at depth \(n\), where all denominators are at most \(\mathrm{Fib}(n+2)<2^n\) for \(n\ge2\). This gives strict escape at the first iterate for every unlisted point. [Denominator bound](OrbitDenominators.lean) · [Axiom audit](DyadicReturnAudit.lean)


The independent GMP replay checks strict dyadic margins at all 56 jumps from depth 5,000,000 through 1,000,000,000 and strict containment of the final Farey interval in a dyadic cell of depth 1,143,231,831. Applying the same grid lemma to those integer inequalities extends the computed census and escape times through exponent **1,143,231,831**. The Lean certificate above stops at 11,432,464. [Replay](verify_billion_farey.py) · [Independent checker](check_farey_jump_search.cpp) · [Checkpoint record](search-1b-checkpoints.txt)
