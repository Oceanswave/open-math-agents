# A smaller rational witness for an additional fixed point

If Minkowski’s question-mark function has an additional fixed point, there is a reduced fraction $p/q\in(5/12,3/7)$ for which
\[
 q>2^{6{,}859{,}316},\qquad q^2\left|?(p/q)-p/q\right|<\frac{8}{65}.
\]
This improves the previous threshold $21/170$ by $1/2210$. The existence of such a witness remains open. [Witness theorem](SignedRationalSeparation.lean)

At the first reversed pair of adjacent fractions, the endpoint denominators determine which of two earlier Farey intervals can be its parent. When the bounds on their ratio allow both choices, the proof checks both. It also keeps both possible signs of each earlier displacement whenever the ordering has not fixed its sign. The resulting finite argument covers sixteen earlier rows. [Signed inequalities](SignedAncestorCuts.lean) · [Soundness of the case splits](SignedWalkCertificate.lean)

The certificate covers 315 intervals for the denominator ratio. Its 361 terminal contradictions use nonnegative linear combinations of three inequalities with exact rational coefficients. The deepest interval requires 17 bisections. The Lean kernel checks each combination and the proof that all cases have been covered. [Certificate](CertifiedSignedWalks.lean) · [Deterministic regeneration](generate_signed_walk_trees.py)

