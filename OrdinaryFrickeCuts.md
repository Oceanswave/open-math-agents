# Finite certificates for positive twist values

For each of the 251 candidate moduli (b), the central value of the quadratic twist of the curve (y^2=x^3-4x) can be enclosed using the first (16b-1) terms of an exponentially weighted series. The smallest certified lower endpoint is greater than 0.06067, at (b=9929). The ordinary central series converges by the translated lattice estimate used in the [disk cancellation proof](GaussianDiskCancellation.md). Lean proves that any ordinary limit equals the accelerated value and verifies the cutoff error and the modular hypotheses for all 251 inputs. [Ordinary limit](OrdinaryFrickeValue.lean) · [Cutoff theorem](GeometricTwistTail.lean) · [Finite input theorem](FiniteFrickeTwists.lean)

Write (r=\exp(-\pi/(4b))) and let (a_n) denote the curve coefficients. After indices (n<N), the error in the accelerated central series is at most
\[
   2r^N/(1-r).
\]
The estimate follows from (|a_n|\le n), the triangle inequality and the geometric series. In this calculation (N=16b), and every tail bound is below 0.08818. The computation uses Euler factors at the odd primes and the Hecke recurrence for prime powers. It rounds the finite polynomial outward at every Horner step and evaluates the tail by repeated squaring with upward rounding. Its integer result digest makes the replay reproducible. [Rational verification script](verify_short_fricke_cuts.py) · [Results](short-fricke-results.txt)

The checker also accepted the project reduction for the ordinary central value and its proof identifying that value with the accelerated sum. The separate implication from analytic nonvanishing to rank zero still depends on the arithmetic input described in the reduction. [Project sources and verdicts](project-even-tunnell)
