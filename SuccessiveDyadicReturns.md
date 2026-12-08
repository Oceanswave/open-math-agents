# When a dyadic and its image both stay close to the diagonal

Let y=J/M be a reduced dyadic with M=2ⁿ and n≥2. Write z=F(y)=P/2ᴺ in lowest terms. The starting and next normalized displacements are S=M|z−y| and S′=2ᴺ|F(z)−z|. The two measurements use their own dyadic grids.

**Through starting exponent 11,432,464, the only y with S′<1 are 1/M and 1−1/M.** They stay next to the endpoints under iteration, since F(1/M)=2⁻⁽ᴹ⁻¹⁾ and F commutes with reflection. At any starting exponent, a different y with S′<1 must satisfy **S<2⁻⁵⁷¹⁶²³³**. A second near return forces a first near return. Once a dyadic orbit has normalized displacement at least one, the same holds at every subsequent iterate. [Finite classification and reflection](ReflectedOrbitReturns.lean) · [Whole-interval threshold and iteration](SuccessiveDyadicReturns.lean)

## The exact test

Use the Farey parent of J/M on the side toward z and denote its denominator by d. The two parents of J/M have denominators summing to M. If z>y, the forward denominator d is the unique integer in (0,M) with Jd≡−1 modulo M. If z<y, it satisfies Jd≡1 modulo M. Write D for the odd numerator of |z−y|=D/2ᴺ. For every k≥0,

$$
S' < 2^{-k} \quad\Longleftrightarrow\quad (d+kM)S<1
\quad\Longleftrightarrow\quad (d+kM)MD<2^N .
$$
Thus a second return can be tested from the initial fraction and its first image, without computing the potentially enormous second image. In particular |F(y)−y|≤1/M² suffices for S′<1. [Exact threshold](OrbitReturnThreshold.lean) · [Farey parent identities](DyadicParentDenominators.lean) · [Quadratic sufficient condition](BirthSuccessiveCriterion.lean)

To see the threshold, the preimage of the dyadic P/2ᴺ is J/M. Moving to the neighboring rank on the relevant side by 2⁻⁽ᴺ⁺ᵏ⁾ changes its preimage to a Farey neighbor at distance 1/[M(d+kM)] from J/M. Strict monotonicity gives the displayed equivalence. The arithmetic proof identifies the signed residual at (N,P) as 2ⁿ times the signed displacement numerator at (n,J).

For a point other than the two endpoint neighbors, d≥2, so S′<1 gives S<1/2. The [whole-interval census](GlobalDyadicReturns.md) leaves four candidates through exponent 11,432,464. All four fail the exact second-return test. Beyond that exponent, reflect into the lower half. For a point with S<1/2 in the lower seed, the dyadic rank P and its two adjacent ranks at level N lie strictly inside the known depth-ten-million dyadic cell. Their corresponding Farey denominators are at least the sum of that cell’s two endpoint denominators, which exceeds 2⁵⁷¹⁶²³³. Applied to the forward parent this proves S<2⁻⁵⁷¹⁶²³³. [Interior denominator bound](DeepReturnDenominators.lean)

## A restriction on displacement numerators along an orbit

No proper dyadic image z=F(y) in this setting has a nonzero inverse-power displacement. If S′≤1 and D′ is the odd numerator of |F(z)−z|, Stern’s diatomic sequence satisfies s(D′)=2ⁿD. In particular 3 divides D′. More quantitatively, whenever 2ᵏ≤D and m=n+k≥6, D′>2^⌊7m/5⌋. [Exact orbit identity](OrbitSternResidual.lean) · [Congruence and growth](SternOrbitConstraints.lean)

The independent [finite-prefix verifier](verify_successive_returns.py) checks 20,470 threshold comparisons for all 4,094 reduced starting dyadics through exponent 12. It directly computes finite prefixes of the second image. The [native reduction and two accepted proofs](project-successive-dyadics) apply successive returns to the open Farey-birth inequality. Whether any further fixed points exist remains open.


