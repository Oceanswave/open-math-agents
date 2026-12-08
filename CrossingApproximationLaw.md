# Rational approximations at a downward crossing

Suppose an adjacent Farey edge strictly inside \((5/12,3/7)\) is reversed: Minkowski's question-mark function \(F\) lies above the diagonal at its left endpoint and below it at its right endpoint. There is a unique fixed point \(x\) in all the dyadic cells obtained by repeatedly taking its reversed child. Each step computes another binary digit of \(x\).

For every sufficiently large \(q\) and every \(r=p/q\) with \(q^2|x-r|\le1\), **\(F(r)\) is strictly between \(r\) and \(x\)**. Hence both the displacement \(|F(r)-r|\) and the new approximation error \(|F(r)-x|\) are smaller than \(|r-x|\). [Nested intervals and uniqueness](DescendingFixedPoint.lean) · [Approximation theorem](DescendingApproximationLaw.lean)

The same \(x\) has reduced approximants of arbitrarily large denominator satisfying
\[
 q^2|F(r)-r| < q^2|x-r|\ \le C,\qquad
 1160 C^2+352 C=105,\qquad C=0.185229056756634\ldots .
\]
Here \(C\) denotes the positive root. Thus a uniform lower bound \(C\) for normalized displacement beyond any finite denominator cutoff would exclude every reversed edge. More generally an eventual floor \(c\le1\) on the normalized displacement of reduced seed fractions transfers to the same eventual floor on \(q^2|x-p/q|\) at the descending fixed point. This gives a badly approximable \(x\) whenever such a positive floor holds and a reversed edge exists. Neither the floor nor a reversed edge has been established. [Simultaneous approximation and transfer](DescendingDiophantineBounds.lean) · [Exact score polynomial](RigidityThreshold.lean)

## How the approximants enter the crossing

The nested dyadic intervals have a unique common point. Each lies strictly inside its matched Farey interval and maps into itself, so the common point is fixed. Consider a nearby rational \(p/q\) in the initial Farey interval. While it lies strictly inside a Farey interval with denominators \(b,d\), the determinant identity gives \(b+d\le q\). The mediant has denominator \(b+d\). If the next split puts \(p/q\) strictly on the opposite side of that mediant from \(x\), the separation of distinct rationals gives
\[
 |x-p/q|>1/[q(b+d)]\ge1/q^2 .
\]
Thus every approximation of quality \(q^2|x-p/q|\le1\) stays in the selected child until it becomes an endpoint. It cannot stay interior forever because both endpoint denominators grow beyond \(q\). At an endpoint the reversal inequalities place its image strictly between that endpoint and \(x\). The initial containment holds automatically for sufficiently large \(q\). [One split](RationalCrossingApproximants.lean) · [Termination](DescendingApproximationLaw.lean)

## Why periodic words improve the threshold

Write \(U=(11+\sqrt{226})/5\), so \(5U^2=22U+21\) and \(C=U/(1+U^2)\). The endpoint denominator ratio \(\max(b,d)/\min(b,d)\) is at least \(U\) at arbitrarily late stages of every reversed chain.

Suppose instead that all later ratios were less than \(U\). Consider two consecutive five-bit blocks. If the second is all zeros, the first must be all ones. To see this, let \(x,y\) be the starting denominators and \(A,B\) those after the first block. Unless the first is all ones, the 32 transition matrices give \((x+y)A\le(5x+4y)B\). The initial ratio bound implies \(A/B<(5U+4)/(U+1)\). After five zeros the new pair is \(A,B+5A\). A ratio below \(U\) there implies \(B<(U-5)A\), contradicting \((U-5)(5U+4)=U+1\). Interchanging left and right gives the complementary rule. Five equal bits occur arbitrarily late by the [continuant estimate and recurrence](RecurringRationalWitnesses.md). Working backwards from one such block therefore forces repetitions of 0000011111 or 1111100000. [32 matrices and inequality](FiveBlockRigidity.lean) · [Backwards induction](DescendingPeriodicBlocks.lean)

There is a finite obstruction to these repetitions. A \(k\)-bit word of value \(t\) repeated after a prefix of length \(n\) and index \(i\) determines the rational
\[
 [i(2^k-1)+t]/[2^n(2^k-1)] .
\]
It lies in every indicated dyadic interval. If the last cell is reversed, this rational lies strictly inside its Farey interval. Its denominator is therefore at least the sum of the two Farey denominators. Every mixed period has a matrix with four positive entries and at least doubles the sum. After \(s\) repeats this proves \(s+1<n+k\). For the forced ten-bit word, sufficiently late repetitions violate the cap. [Rational certificate](ReversedRationalInterior.lean) · [Period cap](PeriodicReversalCap.lean)

At a row with ratio at least \(U\), add the two endpoint distances from \(x\). Their sum is \(1/(bd)\), so one endpoint has normalized distance at most \(bd/(b^2+d^2)\le C\). Both endpoint displacements are strictly smaller than their distances from \(x\). For integer computation put \(M=2^n\), \(Z=q|jq-Mp|\) at vertex \(p/q\) of index \(j\). The strict inequality becomes \(1160Z^2+352ZM<105M^2\). [Integer proof](IntegerRigidityThreshold.lean) · [Native reduction, two supporting proofs and verdicts](project-crossing-rigidity)

The [independent verifier](verify_periodic_rigidity.py) checks 131,008 two-block transitions. All 3,850 transitions with ratios below \(U\) at both ends obey the forced preceding-block rule. It also checks 17,784 periodic identities and 72,361 exact comparisons of the denominator and score tests.

