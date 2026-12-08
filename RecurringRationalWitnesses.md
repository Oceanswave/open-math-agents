# A downward crossing forces infinitely many rational near misses

Let \(F\) be Minkowski's question-mark function. If a Farey edge in \((5/12,3/7)\) has \(F(x)-x\) strictly positive at its left endpoint and strictly negative at its right endpoint, then **for every denominator bound \(Q\)** there is a reduced rational \(p/q\) in this interval with
\[
 q>Q,\qquad q^2|F(p/q)-p/q|<1/\sqrt{29}.
\]
The witnesses can be taken at endpoints of descendants of the original edge. Thus a lower bound \(1/\sqrt{29}\) for all sufficiently large denominators would exclude every downward crossing. Together with the exclusion of fixed contacts this would give exactly five fixed points. The eventual lower bound remains open. An earlier result gives one witness below the smaller threshold \(1/8\). [Recurrent witnesses](RecurrentRationalWitness.lean) · [Conditional count](EventualReversalCensus.lean) · [Single witness below one eighth](EighthRationalSeparation.md)

## Why five identical subdivisions recur

A reversed edge has a unique reversed child because its mediant has nonzero displacement. Following this child yields an infinite chain. At level \(n\) write \(b,d\) for its endpoint denominators. The edge satisfies \(bd<2^n\). Conversely, a previous continuant estimate gives a lower bound on the smaller of \(b,d\) in terms of the number of digits in runs of length at most four. Once \(n\ge6300\), any word with \(\min(b,d)^2\le4\cdot2^n\) has more than \(n/100\) digits in runs of length at least five. Applying this to sufficiently late prefixes gives five consecutive left or five consecutive right moves starting beyond any prescribed level of the original chain. Both ends of those five moves are reversed. [Continuant estimate](SmallDenRunFrequency.lean) · [Extraction on the same chain](RecurrentFiveShears.lean)

## Why two consecutive tests suffice

Let \(L,R>0\) be the absolute endpoint displacements at a reversed edge of scale \(M=2^n\). Unimodularity and the spacing of the endpoint ordinates give
\[
 L+R+1/M=1/(bd).
\]
Hence \(\min(b^2L,d^2R)< bd/(b^2+d^2)\). For \(k\) consecutive left moves the denominators change from \((b,d)\) to \((b,d+kb)\). At least one of the following comparisons holds:
\[
 kbd\le b^2-d^2,\qquad kb(d+kb)\le(d+kb)^2-b^2.
\]
The differences of the right and left sides in these comparisons are opposites. At whichever end the inequality holds, the larger denominator \(x\) and the smaller \(y\) satisfy \(x^2-y^2\ge kxy\). Squaring and adding \(4x^2y^2\) yields \(xy/(x^2+y^2)\le1/\sqrt{k^2+4}\). Right moves interchange the two coordinates. Taking \(k=5\) proves the threshold. [Balance identity](ReversedEndpointBalance.lean) · [Arbitrary run length](ReversedShearBound.lean)

An endpoint of denominator \(q\) has a dyadic image of denominator \(2^h\), with \(h\le q\). Its nonzero displacement is at least \(1/(q2^h)\), while reversal makes it less than the Farey width \(1/(qd)\). Thus the other denominator \(d\) is strictly below \(2^h\). As \(n+2\le q+d\), an endpoint of a reversed edge satisfies \(n+2<q+2^q\). This forces both endpoint denominators past any prescribed cutoff on sufficiently late rows. [Image precision](ReversedEndpointDepth.lean) · [Integer proof from the birth row](ReversedBirthPrecision.lean)

## Integer certificate

At a level-\(n\) vertex \(p/q\) with index \(j\), let \(G=jq-2^n p\). The exact strict test is \(29(qG)^2<(2^n)^2\). The two project proofs show that the repeated blocks occur arbitrarily late and that each sufficiently late block yields a vertex passing this test with \(q>Q\). The remaining project hypothesis is the absence of such vertices above some denominator cutoff. [Integer theorem](IntegerRecurrentSeparation.lean) · [Project reduction and checker verdicts](project-recurrent-witnesses)

The [independent integer verifier](verify_recurrent_witnesses.py) checks the determinant and residual identities on 65,535 actual Farey edges and image precision at 65,551 vertices. It also tests 81,840 shifted placements of a dyadic interval to exercise the strict reversal formulas, including 10,230 five-step placements. These shifted placements are algebra tests. No downward crossing of the question-mark function was found.

