# A common irrational zero frequency, uniform over block positions

Suppose \(0<x<1/2\) is a fixed point of Minkowski's question-mark function and its displacement has a local maximum at \(x\). There is a single irrational number \(\alpha\), independent of \(x\), such that for every \(\epsilon>0\), every sufficiently long block of the binary expansion of \(x\) has zero fraction within \(\epsilon\) of \(\alpha\). The length threshold works simultaneously at every starting position, including the first digit. The ordinary prefix frequency therefore converges to \(\alpha\). [Uniform limit and prefix limit](UniformContactFrequency.lean)

The kernel verifies the following strict enclosure, of width \(1/1{,}378{,}024{,}575{,}142\).
\[
\frac{110175}{568786}<\alpha<\frac{469291}{2422747}.
\]
A recurrence on the three integer matrix traces computes the endpoints. The proof verifies that the recurrence agrees at every stage with the Christoffel-word construction. [Recurrence and enclosure](TraceSlopeEnclosure.lean)

The bound on the log determinant forces both interval endpoints to change infinitely often. The supremum of the lower endpoints is therefore strictly inside every bracket. Any rational \(p/q\) strictly inside a bracket of Farey neighbors of denominators \(m,n\) satisfies \(q\ge m+n\), so no rational belongs to all of them. This also proves uniqueness by rational separation. For each fixed block length \(h\), all sufficiently late blocks have one of the two counts nearest to \(h\alpha\), its floor and ceiling. Partitioning a long block into length-\(h\) pieces bounds the counting error by \(T+N/h+1\), where \(T\) is the finite cutoff and \(N\) the tested block length. [Infinite choices](TraceStageSwitches.lean) · [Nested intervals](NestedTraceSlope.lean) · [Irrationality and block counts](CommonContactSlope.lean) · [Error bound](BinaryBlockAverages.lean)

The independent check reproduces 36 Farey choices, calculates 57 direct word-matrix traces, and tests 117,760 mechanical window counts. The theorem imposes a necessary condition on a hypothetical fixed local maximum. The uniqueness of the lower fixed point in A048820 is still open. [Integer verifier](verify_uniform_contact_frequency.py)

