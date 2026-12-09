# A slope-four test for Minkowski fixed points

If Minkowski’s question-mark function has more than five fixed points, one fixed point \(x\) in \((5/12,3/7)\) lies outside a canonical bisection bracket and satisfies
\[
  \limsup_{t\to x,\ t\ne x}\frac{|F(t)-x|}{|t-x|}\le3.
\]
The same point has \(BD<2^m\) at every sufficiently deep Farey cell selected by its ordinate. Here \(B,D\) are its endpoint denominators. Thus the rational covering criterion for five points works with every fixed \(C>3\), including \(C=4\). [Witness and height estimate](DescendingThreeSlope.lean) · [Cover equivalence](ThreeSlopeCover.lean)

Take the nested path obtained by choosing a downward crossing at every subdivision. Its crossing condition gives \(BD+B+D\le2^m\). Write \(H=\max(B,D)\). Each new midpoint has denominator \(B+D\), and
\[
  2(B+D)^2\le \max(2H^2+5BD,10BD).
\]
Induction from the first crossing at level \(n\) gives \(H_m^2\le H_n^2+(5/2)2^m\). The question-mark function satisfies \(F(s)\le(6/5)s\) throughout the unit interval. At a newly born rational with denominator \(q\), the neighboring Farey charts turn that estimate into an endpoint slope bounded by \((6/5)q^2/2^m\). At the first level where \(F(t)\) leaves the branch followed by \(x\), the midpoint lies between \(x\) and \(t\), with its displacement pointing inward. The endpoint slope bound therefore extends to the secant at \(x\). The ratio \(H_n^2/2^m\) tends to zero as the exit level tends to infinity. [Endpoint estimates](BirthEndpointSecants.lean) · [First exit](DescendingSiblingSecant.lean)

An equivalent condition combines growth and slopes. Every lower fixed point must either have \(BD\ge2^m\) at arbitrarily large levels or admit arbitrarily short secants of slope greater than four. The canonical point satisfies the growth condition. An extra fixed point would supply a point failing both conditions. The project checker accepted the reduction and the proof of this simultaneous failure from a reversed edge. [Exact equivalence](FourSlopeDichotomy.lean) · [Project proofs and verdicts](project-slope-four)

Five independently checked slope-four covers used between 13 and 81 rational probes. At bracket depth 128 and radius \(1/8193\), 81 probes cover the required set. The all-scales condition remains open. [Verifier](verify_four_slope_covers.py) · [Counts and digests](four-slope-results.txt)
