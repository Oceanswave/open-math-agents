# Finite rational covers for Minkowski’s question-mark function

Let \(F\) be Minkowski’s question-mark function and \(J=[5/12,3/7]\). A reversed edge is an adjacent Stern–Brocot pair strictly inside \(J\) with \(F\) above the diagonal on the left and below it on the right.

For \(0\le p\le q\), \(q>0\), take the open interval of radius \(1/q^2\) about \(r=p/q\). If \(F(r)>r\), intersect it with \((-\infty,F(r))\). If \(F(r)<r\), intersect it with \((F(r),\infty)\). Call the resulting interval \(I_{p,q}\). Its endpoints are rational because \(F(r)\) is dyadic.

**There is no reversed edge if and only if, for every integer \(Q\ge0\), finitely many intervals \(I_{p,q}\) with \(q>Q\) cover \(J\).** Repeated representations of a rational center are allowed. They ensure that the center belongs to an eligible interval at every cutoff. Checking a proposed list takes only sorting and strict comparisons of rational endpoints. [Lean equivalence](FiniteCoverReversal.lean) · [Interval definitions](RationalForbiddenIntervals.lean)

If a reversed edge exists, its nested reversed descendants select a fixed point \(x\). Every sufficiently accurate rational approximant of large denominator moves strictly toward \(x\). Whenever \(x\) is inside the radius \(1/q^2\), the truncation at \(F(p/q)\) therefore excludes it. Conversely, an uncovered \(x\) must be irrational. It has arbitrarily large reduced approximants inside \(J\), on each side, with error strictly below \(1/q^2\). To avoid their intervals, \(F\) must be above the diagonal on the left approximant and below on the right. This yields a reversed edge. Compactness supplies the finite subcover. [One-sided rational approximants](IrrationalFareyNeighbors.lean) · [Crossing law](DescendingApproximationLaw.lean)

## Certified denominator range

**Every \(Q\le 2^{2,858,114}\) has a finite cover.** For \(T=\max(Q,4096)\), every point of \(J\) has an approximant \(p/q\in J\) satisfying
\[
   T<q\le 8(T+1)^2+T+12,\qquad
   q^2|x-p/q|\le\tfrac12 .
\]
Take adjacent Farey endpoints with denominators at most the upper bound whose sum exceeds it. If both exceed \(T\), one endpoint has normalized error at most \(bd/(b^2+d^2)\le 1/2\). If one endpoint denominator \(b\) is at most \(T\), use its smallest multiple larger than \(T\). The other denominator is then large enough for the same bound. [Farey bracket proof](BoundedFareyCover.lean)

Throughout this band, \(q^2|F(p/q)-p/q|>1/2\). For reduced denominators above 19 this follows from the existing separation theorem up to \(2^{5,716,233}\). For smaller reduced denominators, rational–dyadic spacing and \(q\ge4096\) suffice. The displacement exceeds the approximation error, so the prescribed open interval contains \(x\). The argument gives coverage for each cutoff in the stated range. The unbounded-cutoff assertion remains open. [Displacement transfer](ExplicitRationalCover.lean) · [Certified range](CertifiedCoverRange.lean)

## Directly checkable covers

The verifier subdivides \(J\) at Farey mediants, constructs an interval chain, and independently recomputes each dyadic image by Euclidean quotients. At the cutoff \(Q=256\) the chain uses 2,382 intervals with largest denominator 9,581. At \(Q=1024\) it uses 48,602 intervals with largest denominator 151,261. In each case consecutive open intervals strictly overlap and the first and last extend past the endpoints of \(J\). [Verifier](verify_forbidden_covers.py) · [Chain sizes and SHA-256 hashes](forbidden-cover-tests.txt)

The project checker accepted the reduction and both supporting proofs. The remaining child asks for covers at every cutoff. [Checker verdicts and submitted Lean sources](project-finite-covers)

