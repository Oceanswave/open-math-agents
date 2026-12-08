# Counting fixed points using adjacent Farey edges

Let \(F\) be Minkowski's question-mark function. At level \(n\) write the Stern–Brocot vertices in increasing order as \(a_i/b_i\), starting at \(0/1\). Their images are \(i/2^n\). Let \(r_n\) count adjacent pairs strictly inside \((5/12,3/7)\) for which
\[
       2^n a_i < i b_i,\qquad (i+1)b_{i+1}<2^n a_{i+1}.
\]
The displacement starts positive and ends negative on each counted edge.

* At least \(4r_n+5\) distinct fixed points exist on \([0,1]\) for every \(n\ge5\).
* For every integer \(K\ge0\), the unit interval has at most \(4K+5\) fixed points exactly when \(r_n\le K\) for all \(n\ge5\).
* If the fixed set is finite, \(4r_n+5\) equals its cardinality at every sufficiently late level. The fixed set is infinite if and only if \(r_n\) is unbounded.

The upper bounds use the submitted [proof excluding fixed contacts](NoFixedContact.md). The [Lean theorem](ExactReversalCensus.lean) takes the exclusion of all lower fixed contacts as an explicit hypothesis. The finite-row lower bound and the count of new reversed edges under one subdivision have unconditional Lean proofs. The existence of even one reversed edge is open. [Lean audit](ReversalCountAudit.lean)

## Why the count is exact

At depth \(5+k\) the seed endpoints have indices \(13\cdot2^k\) and \(14\cdot2^k\). Their displacement signs are negative and positive. No seed vertex has zero displacement. Reading the signs from left to right gives exactly one more change from negative to positive than from positive to negative. There are therefore \(2r_{5+k}+1\) sign-changing edges. Each contains a fixed point in its open interior. Reflection about \(1/2\) gives the upper-half partners, and \(0,1/2,1\) provide the other three. A reversed edge has exactly one reversed child, so \(r_{n+1}-r_n\) counts exactly the reversed children whose parents were not reversed. [Row identity](CrossingCensus.lean) · [Distinct roots](CensusBrackets.lean) · [Subdivision formula](ReversalCensus.lean)

To bound the count in the other direction, choose any finite set of lower fixed points. Put disjoint open intervals about them inside the seed. Each interval contains a point of positive displacement and a point of negative displacement by the exclusion of fixed local extrema. Continuity gives open neighborhoods of these sample points preserving their signs. Every sufficiently fine Farey mesh meets all the neighborhoods simultaneously. At least one edge changes sign within each of the original intervals. Thus the size of any finite sample of lower fixed points is bounded by \(2r_n+1\) for every sufficiently large \(n\). A uniform bound on \(r_n\) forces finiteness. For a finite fixed set use all lower fixed points as the sample. [Simultaneous detection](DetectAllCrossings.lean) · [Final cardinality theorem](ExactReversalCensus.lean)

## An arithmetic restriction on the remaining search

Write \(M=2^n,\ H=2n+4\). If no lower Liouville fixed point exists, every reversed edge with endpoint denominators \(b,d\) satisfies
\[
                M(b^2+d^2)+H(bd)^2\le HbdM.
\]
Each endpoint displacement has magnitude at least \(1/(Hq^2)\) for its corresponding denominator \(q\). At an odd birth vertex this follows from the Liouville witness criterion. Inherited vertices retain the inequality. The two signed displacements and the intervening dyadic width \(1/M\) sum to the Farey width \(1/(bd)\). Clearing denominators gives the stated bound. Consequently a reversal exists exactly when either the odd birth test succeeds or some reversed edge passes the displayed inequality. [Width proof](ReversalHeightBudget.lean) · [Integer equivalence](OrdinaryReversalTest.lean) · [Project reduction and its integer proof](project-reversal-budget)

