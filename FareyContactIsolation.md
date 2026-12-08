# A trace determines which return word can repeat

Suppose a fixed point x of Minkowski’s question-mark function lies strictly between 0 and 1/2 and is a local maximum of ?(y)−y. Choose any Farey interval obtained from the fractions 1/6 and 1/5 by successive mediant subdivisions, with upper fraction a/m and lower fraction b/n. Write L=m+n, k=a+b, and let τ be the trace of the digit matrix of the Christoffel word of slope k/L.

Assume that for some irrational α in the interval satisfying the two Farey bracket conditions, every block of fewer than L digits starting from position T has either the floor or the ceiling of its length times α zeros. The two return words at the central factor have lengths m and n. There is a constant C depending on x such that, before absolute bit position **2T+18L+C**, there is a return after which the following rule holds.

| Trace test | Return word that cannot occur twice consecutively |
|---|---|
| τ² < 2ᴸ | The return of length n, starting at phase k−1 |
| τ² ≥ 2ᴸ | The return of length m, starting at phase k |

This removes the suffix-order hypothesis from the previous cutoff. Both the choice of return word and the coefficient of L are uniform across every mediant subdivision of this initial interval. [Full Lean theorem](FareyContactIsolation.lean) · [Cutoff construction](DirectedReturnIsolation.lean) · [Trace identities at every subdivision](FareyRefinementTraces.lean)

For a mixed pair of returns the comparison uses the actual fixed-point suffix at both ends. Its forward parameter lies between the two parent eigenrays. The past comes from the row of the actual Stern–Brocot cell. Once the past contains at least 6(L+3) digits after the first return, its effect is close enough to a row between the two left eigenrays to preserve the strict sign of the mixed gain. The local-maximum inequalities then order the two suffixes. At the first return of the other type, that ordering rules out every later double of the designated type. [Actual suffix comparison](FixedMixedVisitOrder.lean) · [Finite past](FiniteTiledPast.lean) · [Perturbed gain](DistortedLoopSecants.lean)

The all-length digit-count induction and the original count of fixed points remain open in this formal development. The comparison also has a stand-alone integer test on finite products in both multiplication orders. [Verification script](verify_farey_contact_isolation.py)

