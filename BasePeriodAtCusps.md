# A positive radial period for the curve of conductor 64

For \(E:y^2=x^3-4x\), let \(a_n\) denote its integer L-series coefficients and let \(P(t)=\sum_{n\ge1}a_ne^{-nt}/n\). Lean proves that the radial central value at the untwisted cusp exists, is positive, and equals \(2P(\pi/4)\). This proof uses the functional equations of classical theta kernels in Mathlib. The independent rational computation gives \(0.92703733865068595921692517359763002310879941176088345279296402252801\) as its first 68 decimal digits. [Reflection and limit](CentralFrickePeriod.lean) · [Reproduce the enclosure](verify_cusp_periods.py)

Write \(H(t)=\sum a_n e^{-nt}\) and \(c=\pi/4\). The Gaussian integer formula for \(a_n\) separates \(H(t)\) into a product of theta series on \(x=1\bmod 4\) and \(y=0\bmod 2\). Pairing consecutive signed terms gives positivity of the odd quarter kernel on the large-parameter interval. The sine kernel and its functional equation cover the complementary interval. Together the two theta transformations give \(H(t)=(c/t)^2H(c^2/t)>0\) for every \(t>0\). [Gaussian coefficient identity](GaussianHeatTrace.lean) · [Quarter-kernel positivity](QuarterThetaPositivity.lean) · [Theta transformation](QuarterFricke.lean)

Termwise differentiation gives \(P'=-H\), and \(P(t)\to0\) at infinity. The derivative of \(P(t)+P(c^2/t)\) vanishes, so evaluating at \(c\) gives \(P(t)+P(c^2/t)=2P(c)\). Strict decrease gives \(P(c)>0\). For the numerical enclosure, two alternating arctangent series bound \(\pi/4\), another alternating series bounds its negative exponential, and interval Horner evaluation sums the first 250 coefficients. The error is at most \(18(252)2^{-250}\) from the tail, plus the reported outward rounding. [Derivative, monotonicity, and decay](PositiveCentralPeriod.lean) · [Numerical certificate](verify_cusp_periods.py)

The same coefficients satisfy an exact finite Hecke identity for every odd prime and every complex weight. Assuming the translated half-disk estimate stated in the previous release, each periodic weight has both an ordinary central limit and the same radial limit. For the additive periods \(F(x)\) at rational arguments this gives
\[
  \sum_{j=0}^{p-1} F((x+j)/p)+F(px)=a_p F(x).
\]
The replay checks 10,840 coefficient and residue-distribution identities using integer arithmetic and fractions. [Finite distribution identity](DistributionAtCusps.lean) · [Additive period identity](CuspHeckeOrbit.lean) · [Translated half-disk estimate and citation](ReflectedHalfDisks.md)

The project checker accepted the reduction to ordinary cusp limits, period identification, and Abel convergence, together with the direct proof of the Abel step. The identification of the full reflected table is still open in this project route. The positive radial base establishes the normalization at the zero character. [Project files and checker verdicts](project-even-tunnell)
