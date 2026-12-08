# An integer test for the two extreme fixed points

Let $l$ and $u$ be the least and greatest fixed points of Minkowski’s question-mark function in $[5/12,3/7]$. At depth $n$, their binary addresses select Stern–Brocot intervals. Write $a,b$ for the denominators of the two endpoints, in increasing order of their rational values. At every depth $n\ge16$,

* the interval for $l$ satisfies $2^n\le2a(a+b)$,
* the interval for $u$ satisfies $2^n\le2b(a+b)$.

These bounds come from the sign of the displacement outside each extreme fixed point and an estimate for the neighboring Stern–Brocot interval. If $\max(a,b)^2\le2^n$ and $n\ge16$, the next four binary digits of $l$ cannot all be zero, and its next seven cannot all be one. At $u$ the two digit values exchange roles. [Directional bound](DirectionalExtremalBudgets.lean) · [Run bounds](InteriorExtremalBudgets.lean)

The finite test retains an address only if its dyadic cell and Stern–Brocot interval meet, its prefix satisfies the existing binary interior conditions, and the appropriate denominator bound holds at every prefix from depth 16. For each reduced $p/q$ in the seed interval with $q\le n$, some part of the dyadic cell must also lie outside the open rational exclusion interval from the previous theorem. This last test follows by clearing the positive denominators. [Integer predicate](ExtremalPrefixDecision.lean) · [Rational exclusion formulas](ExtremalFibonacciSeparation.md)

The full five-fixed-point conjecture is equivalent to the following assertion. For every prefix length $h$ there exists a depth $n\ge h$ such that every surviving left address $i$ and right address $j$ with $i\le j$ share their first $h$ binary digits. The extremal points supply a surviving ordered pair at every depth. Agreement for every $h$ forces $l=u$. The unbounded agreement assertion is open. [Project reduction](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R1.lean) · [Kernel verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R1-verdict.json) · [Extremal witnesses and squeezing proof](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R1.H2.lean) · [Proof verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R1.H2-verdict.json)

An independent integer traversal found one candidate on each side at depths 16, 32, 64, 128, 256 and 512. The two addresses agreed at each of these depths. A separate fraction-based test compared 2,604 rational exclusions, including 672 cells lying strictly inside an excluded interval. [Replay](verify_extremal_prefix_decision.py)

