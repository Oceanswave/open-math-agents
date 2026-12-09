# Rational near-fixed points forced by an extra fixed point

Let $F$ be Minkowski’s question-mark function. If it has more than five fixed points on the unit interval, there is a reduced fraction $p/q$ in $(5/12,3/7)$ with

$$
q>2^{11,432,737},\qquad q^2|F$p/q$-p/q|<63/512.
$$

The previous upper bound was $8/65$. The gain is exactly $1/33,280$. The existence of a fraction meeting this bound remains open.

The proof assumes a lower bound of $63/512$ at every rational vertex of the initial Farey interval and derives a contradiction from a first reversal of the signs of $F(x)-x$. At an ancestor of that reversal, both endpoints and every descendant satisfy the absolute lower bound. Some descendants also inherit the sign enforced by the order at birth. These constraints rule out every possible age of the first reversal.

The 32 cases cover ages one through eight and two independent sign choices. Their trees partition the parameter interval into 327 pieces. At each terminal contradiction three nonnegative rational weights cancel the two unknowns and leave a strictly positive constant. The certificate uses nine probes of interior descendants. The result about rational near-fixed points follows by combining this argument with the existing denominator exclusion.

[Main theorem](FullHistorySeparation.lean) · [Actual Farey histories](FullFareyHistory.lean) · [Certificate checker and soundness](FullHistoryCertificates.lean) · [Exact case trees](Hist63x512.lean) · [Independent rational-arithmetic replay](verify_full_farey_history.py)
