# A fixed slope test for the five-point conjecture

If the conjecture fails, there is a fixed point $x$ in $(5/12,3/7)$ distinct from the canonical bisection point at which every sufficiently short secant through $x$ has absolute slope at most $36+\varepsilon$, for each $\varepsilon>0$. The radius may depend on $\varepsilon$. The proof constructs one $x$ for all positive $\varepsilon$. [Local slope theorem](ReversePointwiseBound.lean)

This gives an equivalent test using rational intervals. Fix a rational $C>36$, for example $C=37$. At Stern–Brocot row $h$ let $r$ be vertex $i<2^h$ and put $y=i/2^h$. The corresponding probe consists of the real $x$ satisfying
$$
 |r-x|<1/(m+1),\qquad C|r-x|<|y-x|.
$$
Its endpoints are obtained by intersecting $(r-1/(m+1),r+1/(m+1))$ with the interval having endpoints $r-(y-r)/(C-1)$ and $r+(y-r)/(C+1)$, in increasing order. For every $n,m$, remove the **open** canonical bisection bracket after $n$ steps from the closed seed $[5/12,3/7]$. Exactly five fixed points exist if and only if every resulting closed set has a finite cover by these probes. Each individual cover can be checked by rational comparisons. [Equivalence](RationalSecantCover.lean)

The whole seed already has a finite probe cover, even before removing the canonical bracket, for every
$$
 C\le 2^{4,586,458}, \qquad m+1\le 2^{36,586,458}.
$$
The 32-millionth Farey row contains all the possible lower fixed points in a single spatial interval. Its ordinate width is $2^{-32,000,000}$ and its denominator product is strictly greater than $2^{36,586,458}$. At least one endpoint therefore supplies the required strict secant inequality at each fixed point in that interval. At a point moved by the function, arbitrarily close probes exist by continuity. Compactness yields the finite cover. [Kernel-checked finite range](SteepCellCover.lean) · [Exact denominator comparison](SteepCellMass.lean)

For a general point $x$ of the unit interval, the question-mark function has a finite pointwise Lipschitz bound there if and only if the quantities $BD/2^n$ are bounded over the Farey cells selected by the ordinate $F(x)$. Here $B,D$ are the endpoint denominators. The backward implication bounds adjacent cell widths using the recurrence for Farey neighbors. For a descending fixed branch, $BD<2^n$ eventually, and the squares of the endpoint denominators satisfy $H_{n+1}^2\le H_n^2+3BD$, where $H_n=\max(B,D)$. [Pointwise equivalence](PointwiseFixedGrowth.lean) · [Neighboring cells](NeighborSecantBound.lean)

An independent exact-rational search produced covers with 119 to 195 probes in six test cases. For $n=128,m=8192$, it used 195. The all-scales condition is still open. [Replay](verify_rational_secant_covers.py) · [Counts and digests](rational-secant-covers-results.txt)

A separate project reduction and its checked numerical inequality formalize the logarithmic denominator budget in the earlier extremal-approximation theorem. [Project submissions](project-pointwise-growth) · [Extremal inequality](GoldenExtremalGap.md)
