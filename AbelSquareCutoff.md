# Square truncation at the cusps

The project checker verified that the finite sums already used in the Jacobi Fourier calculation have the same reflected limits as the full radial series, whenever the normalized coefficients have polynomial growth. This removes the moving truncation from the cusp-period calculation for MO 191889. [Project proof](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H3.lean) · [Checker verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.H3-verdict.json)

At radius r = m/(m+1) keep the first (m+1)² terms. For n at or beyond this cutoff, put x = n/(m+1). We have n ≤ x² and rⁿ ≤ exp(−x). The exponential series gives rⁿ nˢ ≤ (2s)! for every natural s. Thus if |aₙ| ≤ C nᵏ for n > 0, every omitted term has norm at most C(2k+4)!/n². This bound applies to all the additive characters in the cusp sums. Each fixed term eventually enters the retained prefix. Dominated convergence makes the tail tend to zero. [Termwise bounds](AbelSquareCutoff.lean) · [Reflected-limit transfer](AbelPacketApproximation.lean)

Lean also derives a global bound for |aₙ/n|, n > 0, from Hecke’s coefficient estimate for any weight-two cusp form on an arithmetic subgroup. Identifying the specified elliptic curve’s coefficients with those of the cusp form and identifying its reflected periods remain formal obligations on this route. [Weight-two corollary](WeightTwoRadialLimits.lean) · [Exact geometric-series replay](verify_abel_cutoff.py) · [Project reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H2.R1.lean)

