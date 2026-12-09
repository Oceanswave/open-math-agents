# Central radial periods for 251 quadratic twists

All 251 quadratic twists in the finite candidate table have a strictly positive radial period. Lean proves the analytic identity below. An independent integer calculation checks its hypotheses for each modulus and encloses each value strictly above zero. The smallest lower endpoint exceeds $0.14885535$, at $b=9929$. The largest upper endpoint is below $9.47736703$, at $b=5881$. [Interval calculation](verify_accelerated_twists.py) · [Candidate table](even-twist-symbols.json)

Let $a_n$ be the coefficients of $y^2=x^3-4x$ and let $χ_b$ be the Jacobi character. For squarefree $b\equiv1\pmod4$ admitting a square root of $-1$ modulo $b$, the radial limit satisfies
$$
 L_b=2\sum_{n\ge1}\frac{a_n\chi_b(n)}n e^{-\pi n/(4b)}.
$$
The proof decomposes a weighted Gaussian lattice sum into residue classes and applies Poisson summation. The finite Fourier transform of $χ_b(x^2+y^2)$ is $bχ_b(i^2+j^2)$. Reflecting the first dual coordinate then gives the heat transformation with positive sign. Integrating its derivative identity at the reflection point yields the series. [Finite Fourier transform](BinaryJacobiFourier.lean) · [Residue calculation](TwistResiduePhases.lean) · [Heat transformation](SplitTwistFricke.lean) · [Central value](AcceleratedTwistPeriod.lean)

The interval replay enumerates Gaussian lattice points for $n\le48b$, uses outward rounding for every exponential weight and bounds the entire remaining tail using $|a_n|\le n$. The 251 enclosures for $2\sqrt b L_b/L_0$ each contain the corresponding integer in the modular-symbol table and have width below $4.611\times10^{-10}$. Exact identification with that integer still requires a period relation or an integrality theorem. The positivity assertion uses the interval lower endpoints alone. [Individual enclosures and exact Fourier checks](verify_accelerated_twists.py)

Lean also proves the good-prime Hecke relation among the additive radial limits for every rational cusp, including nonprimitive fractions. [Hecke distribution](RadialHeckeDistribution.lean)
