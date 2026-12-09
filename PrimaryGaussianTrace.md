# The signed sum-of-two-squares formula for the split prime coefficients

Let `aₙ` be the actual L-function coefficients of `y² = x³ − 4x` over the rationals. For a prime `p ≡ 1 (mod 4)`, choose a representation `p = x² + y²` with `x ≡ 1 (mod 4)`. Lean proves that such a representation exists and that every such representation gives `aₚ = 2x`. For instance, `13 = (−3)² + 2²` gives `a₁₃ = −6`.

The kernel-checked argument obtains the two coordinates from a quartic Jacobi sum. The character values belong to `{0,1,−1,i,−i}`, so the sum has Gaussian integer coordinates. Its squared norm is `p`. To determine the sign of the real coordinate, the proof partitions the negative values of the quadratic character of `t(1−t²)` into sets of four under negation and inversion. This gives `aₚ ≡ 2 (mod 8)`. Gaussian division proves uniqueness of the resulting real coordinate.

For every `n ≥ 0`, with `u = x + iy` and `v = x − iy`, the same proof gives the prime-power coefficient

```
a_(p^n) = Σ (u^j v^(n−j)),  j = 0,…,n.
```

A separate finite calculation compares every coefficient through index 16,384 with the sum of the real coordinates over `x ≡ 1 (mod 4)`, `y` even, and `x² + y² = n`. Extending that lattice formula to all indices and proving sufficient cancellation in its twisted partial sums are further steps toward the ordinary central Dirichlet series. The original MO minimum already has a separate finite arithmetic proof.

[Signed trace](UniqueSplitTraceCoordinate.lean) · [Quartic Jacobi coordinates](GaussianJacobiCoordinates.lean) · [Prime powers](GaussianPrimePowerTrace.lean) · [Arithmetic replay](verify_primary_gaussian_trace.py)

For historical context, explicit point-count formulas for curves of the form `y² = x³ − ax` are part of the classical complex-multiplication theory. [Rubin and Silverberg, *Point counting on reductions of CM elliptic curves*](https://arxiv.org/abs/0706.3711)
