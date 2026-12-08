# Computing the extreme fixed points of Minkowski’s question-mark function

Write (F) for the question-mark function. All lower fixed points lie inside the dyadic cell with endpoints 27549/65536 and 27550/65536. The leftmost and rightmost lower fixed points both have algorithms for computing their binary digits. The same construction gives a finite rational approximation to the entire lower fixed set at any prescribed precision.

The termination proof uses the [written geometric theorem](NoFixedContact.md) that every neighborhood of a lower fixed point contains both signs of the displacement. Lean proves the implications from the equivalent finite repetition hypothesis, as well as the unconditional validity of each finite inclusion and exclusion certificate. Whether the two extreme points agree is open.

## The test for a cell

At level n, pair the closed dyadic cell [j/M,(j+1)/M], where M=2ⁿ, with its matched Farey interval [a/b,c/d]. Common points of the two intervals are necessary for a fixed point. Store b, d, A=Ma−jb and B=(j+1)d−Mc. If A>b or B>d, the intervals are disjoint and the cell can be discarded. If the intervals overlap and AB≥0, the displacement has opposite weak signs at the Farey endpoints. Continuity and monotonicity give a fixed point in the dyadic cell. [Register certificates](RegisterRootCertificates.lean)

Set E=2A−2B+d−b. The left child stores (b,b+d,2A,−E) and the right stores (b+d,d,E,2B). Test the descendants breadth first. Finding a bracket proves inclusion. Exhausting the queue proves exclusion. For an empty cell compactness gives finite exclusion. For an occupied seed cell its fixed point is interior because the endpoints are dyadic. Arbitrarily close points of opposite signs give a sign change on a finite matched mesh. [Finite bracket](RegisterDescendantBracket.lean) · [Termination and correctness](RegisterOccupancyDecision.lean)

## Extreme points and approximations

Choosing the left child whenever it is occupied computes the leftmost fixed point. Giving the right child priority computes the rightmost. At step n each retained cell has width 2⁻⁽¹⁶⁺ⁿ⁾. Keeping *all* occupied children gives a finite list of rational midpoints. Every fixed point lies within 2⁻⁽¹⁷⁺ⁿ⁾ of a listed midpoint and each midpoint lies within the same distance of a fixed point. This is a two-sided Hausdorff error bound even if the fixed set is infinite. The original claim of exactly five fixed points is equivalent to agreement of the two extreme binary prefixes at every depth. [Extreme points](OccupiedExtremalPaths.lean) · [Hausdorff approximation](ComputableFixedSet.lean) · [Equivalence](ComputableDiameterTest.lean)

An [independent integer implementation](verify_fixed_enclosures.py) follows both children down to depth 4,096. It finds one occupied cell at each depth. The sibling decisions examine 8,162 states in total, at most three in a single decision, with at most two extra levels. The [checkpoint file](fixed-enclosures-4096.json) records exact short prefixes and hashes. This finite computation certifies those enclosures unconditionally. The infinite equality of the two digit streams remains to be decided.

