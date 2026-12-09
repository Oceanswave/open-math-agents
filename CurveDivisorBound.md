# A divisor bound and absolute convergence of the quadratic twists

For the curve (y² = x³ − 4x), let aₙ be the integer coefficient of its L-function and let d(n) count the positive divisors of n. Lean proves |aₙ| ≤ d(n)√n for every positive integer n. Consequently, for every natural b the Dirichlet series with coefficients (n/b)aₙ, using the Jacobi symbol, converges absolutely throughout Re(s) > 3/2. Convergence at s = 1 remains open on this approach.

At each prime p ≡ 1 mod 4, choose a quartic character χ whose square is the quadratic character ψ. Counting the fibers of squaring gives the trace as −ψ(−8) times the sum of the Jacobi sums J(χ,ψ) and J(χψ,ψ). Each has absolute value √p. The earlier coefficient formula handles the primes p ≡ 3 mod 4 and the bad prime 2. For an odd prime the two roots of X² − aₚX + p have absolute value √p. The prime-power recurrence now gives |a(p^e)| ≤ (e+1)p^(e/2), where the index is p to the power e. Multiplicativity gives the divisor bound. The Dirichlet convolution of two constant sequences majorizes the absolute twist series after a shift by 1/2.

[Characters](QuarticTraceCharacters.lean) · [Trace identity](SplitPrimeJacobiTrace.lean) · [Prime bound](CurvePrimeHasseBound.lean) · [Divisor bound](CurveDivisorBound.lean) · [Absolute convergence](TwistAbsoluteHalfPlane.lean)

The independent replay computes both Jacobi sums as pairs of integers, compares them with point counts, and verifies the divisor bounds through n = 4096. Run `python3 verify_curve_hasse.py` or use the full Lean replay in `verify.sh`.
