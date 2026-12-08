# Two finite rational covers characterize the five fixed points

Let \(F\) be Minkowski’s question-mark function and \(J=[5/12,3/7]\). The five-fixed-points conjecture holds **if and only if** both covering tests below succeed at every integer cutoff \(Q\). Each test admits a finite list of rational intervals that can be verified by sorting their endpoints. The equivalence includes fixed points where the displacement touches zero. [Lean theorem for the original OEIS statement](RationalOnlySignedCovers.lean)

Both tests may use a **drift interval** between a rational \(r\in[0,1]\) and \(F(r)\), with endpoints omitted. Such an interval contains no fixed point, by monotonicity. Every nonfixed point in \(J\) lies in one of these intervals, by continuity and rational density. [Drift intervals](RationalDriftArcs.lean)

* In the **left** test, one may additionally use \((p/q,\ p/q+1/q^2)\) when \(q>Q\), \(0\le p\le q\), and \(F(p/q)<p/q\).
* In the **right** test, one may additionally use \((p/q-1/q^2,\ p/q)\) when \(q>Q\), \(0\le p\le q\), and \(p/q<F(p/q)\).

Each list must cover all of \(J\), including its endpoints. Because every interval endpoint is rational, a finite list covers \(J\) precisely when it covers the rationals in \(J\). [Boundary argument](RationalArcBoundaries.lean) · [Rational cover equivalence](RationalOnlySignedCovers.lean)

## Why both tests are necessary and sufficient

If there is only one fixed point \(x\) in \(J\), the signs at its endpoints force \(F(t)<t\) on its left and \(F(t)>t\) on its right. The irrational number \(x\) has arbitrarily large reduced rational approximants separately on each side with \(q^2|x-p/q|<1\). One such approximant supplies a permitted interval containing \(x\) for each test. Drift intervals cover every other point, and compactness gives a finite list. [Outward approximants](OutwardRationalCovers.lean)

If \(J\) contains two fixed points, between them is a fixed \(z\) with a one-sided neighborhood on which \(t\le F(t)\) to its left or \(F(t)\le t\) to its right. This follows by taking the first zero after a strictly positive value of the displacement, or by using the nonpositive displacement between the original two fixed points. Beyond some cutoff, every permitted approximation to \(z\) is inside that neighborhood. One side then lacks a signed interval covering \(z\); no drift interval can cover it. [One-sided sign lemma](OneSidedFixedBound.lean) · [Complete criterion](TwoSidedFiniteCriterion.lean)

## A uniform finite range

**Both tests succeed for every \(Q\le2^{5,716,230}\).** Write the endpoints of the certified ten-millionth Farey cell as \(a/b<c/d\). All lower fixed points are inside it. The left witness is its parent \((a-c)/(b-d)\), and the right witness is \(c/d\). Put \(q=b-d\). The integer certificate verifies \(2^{5,716,230}<q<d\) and \(bc-ad=1\). For all fixed points in the cell the normalized distances from the two witnesses are at most \(q/d\) and \(d/b\), respectively. The required signs follow from the enclosure of all fixed points and the opposite signs at the ends of \(J\). Thus one signed interval on each side suffices throughout the certified range, with finitely many drift intervals covering the rest. The unbounded assertion remains open. [Parent determinant argument](SignedWitnessPair.lean) · [Ten-millionth cell certificate](TenMillionSignedCovers.lean)

For a direct example, at \(Q=2^{4096}\) the search produced a left cover and a right cover of **97 intervals each**, with one signed interval in each. Its independent verifier recomputes every rational’s image by Euclidean quotients and checks strict overlap from one end of \(J\) to the other. The larger uniform range above uses the Lean enclosure and compactness. [Exact construction and verifier](verify_signed_covers.py) · [Counts and chain digests](signed-cover-extended.txt)

The project checker accepted the reduction and the proofs that lift rational cover tests and produce an uncovered side from any two lower fixed points. [Submitted files and checker verdicts](project-signed-covers)

