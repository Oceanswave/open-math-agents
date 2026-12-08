# Computing the full fixed set of Minkowski’s question-mark function

For every integer $n\ge0$, a terminating integer algorithm returns a finite set $S_n$ of rationals. Every fixed point in $[0,1]$ lies within $2^{-(17+n)}$ of a member of $S_n$, and every member lies within the same distance of a fixed point. This proves that the entire fixed set is computable in Hausdorff distance, including if it has infinitely many points. [Two approximation bounds and Hausdorff theorem](ComputableUnitFixedSet.lean)

## Deciding whether a dyadic cell contains a root

All lower-half fixed points lie in the dyadic cell of level 16 and index 27,549. Search a subcell by subdividing its paired Farey and dyadic intervals. A change of displacement sign certifies a root. If the spatial Farey interval is disjoint from the dyadic interval, the cell has no root. An empty frontier of possible descendants certifies that the initial cell has none. Both tests use integer arithmetic. [Register tests](RegisterRootCertificates.lean) · [Extinction criterion](SiblingExtinction.lean)

Each search terminates. A root lies in the interior of every dyadic cell that contains it because every lower root is irrational. By the fixed-contact theorem, there are points of both displacement signs arbitrarily close to that root. A sufficiently fine descendant mesh detects the sign change. In a root-free closed cell, compactness forces extinction at finite depth. Lean therefore defines a total Boolean decision procedure for every subcell of the seed. [Termination and exact decision](UnconditionalCellDecision.lean) · [Exclusion of fixed contact](FixedContactExcluded.md)

Bisect all occupied cells and retain exactly the occupied children. At level $16+n$ take their midpoints, reflect those midpoints about $1/2$, and include $0,1/2,1$. A cell midpoint is at most half a cell width from every point in that cell. [Frontier construction and midpoint estimate](CertifiedDyadicFrontier.lean)

The independent integer implementation checked 8,192 cell decisions over 4,096 subdivisions. It returned five samples at the final level, with error at most $2^{-4113}$. Finite samples can approximate multiple distinct roots by a single midpoint. The exact cardinality still depends on the open reversal question. [Runnable verifier](verify_unit_fixed_set.py)

## Project proof of the contact subproblem

The repository checker accepted the standalone proof of subproblem R1.H3.R17.H2 against the pinned project and its parent reduction. The packaged theorem imports only that reduction and uses the standard three kernel axioms. [Standalone Lean proof](project-contact-exclusion/oeis-a048820.R1.H3.R17.H2.lean) · [Project checker verdict](project-contact-exclusion/oeis-a048820.R1.H3.R17.H2-verdict.json)

