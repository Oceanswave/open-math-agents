# Two-step escape through exponent 22,865,466

Lean proves that every candidate coarsest midpoint with reduced denominator `2^N`, for `N ≤ 22,865,466`, leaves the intersection of its binary parent, Farey parent and the seed [5/12,3/7] within two iterations. Only five candidate midpoints start inside the seed. The first leaves at iteration two and the others at iteration one. The previous twenty-million-row calculation supplied the Farey intervals and the common binary prefix. The new proof uses each jump to exclude small displacements at **every intermediate denominator exponent**. [Extended displacement census](ExpandedDyadicCensus.lean) · [Two-step theorem](ExpandedSplitEscape.lean)

The project-format proof for the earlier bound of 11,432,464 reconstructs the necessary Farey intervals from 113 jump lengths. Given a verified jump from one row to a later row, containment in the new binary cell rules out every intermediate small displacement for a midpoint starting in the seed. The project checker separately verifies the list of five exceptions and their exit times. [Standalone finite-range proof](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R3.H1.R1.H1.R1.H2.lean) · [Verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R3.H1.R1.H1.R1.H2-verdict.json) · [Schedule lemma](BlockStepRanges.lean)

## Rational thresholds at any depth

To compare the question-mark image f(x) with a rational threshold y, write the binary expansion of y as a finite prefix followed by a repeating word. Every rational y in [0,1) has this representation. The prefix selects a Farey interval. To the left or right of that interval, order already decides the comparison. Inside, express x in Farey coordinates (u,v) and let a/b, c/d be the endpoints of the interval encoded by the repeating word. The sign of

$$(au+cv)(u+v)-v(bu+dv)$$

decides whether f(x) is below, equal to or above y. For rational x, all the arithmetic can be performed on integers. The proof compares f(x) with the affine binary branch for the repeating word and uses the strict monotonicity of f. [Existence of a periodic word](RationalLevelWords.lean) · [Quadratic sign proof](RationalLevelQuadratic.lean) · [Integer comparison](RationalLevelComparison.lean)

For a midpoint z, its Farey mediant y satisfies f(y)=z. Consequently z belongs to the **second image** of a rational interval [L,R] exactly when f(L) ≤ y ≤ f(R). Two integer quadratic comparisons decide this without computing either second iterate. An independent replay compared 384 rational thresholds with 475 inputs, and recovered the five exit times without constructing their escaping images. The universal exclusion above the finite bound remains open. [Second-image proof](SecondImageCertificate.lean) · [182,400 exact comparisons](verify_rational_levels.py) · [Axiom audit](RationalLevelAudit.lean)

