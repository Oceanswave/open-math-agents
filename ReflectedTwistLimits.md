# From reflected cusp periods to a twisted central value

The finite Fourier step in the modular-symbol rank argument now has a kernel-checked proof. For every odd positive squarefree modulus b, the Jacobi symbol defines a primitive complex Dirichlet character χ of conductor b. For every proper divisor d of b, the proof uses a quadratic nonresidue modulo a prime dividing b/d and the Chinese remainder theorem to find a unit equal to 1 modulo d with character −1. This excludes a conductor dividing d. [Primitive character proof](PrimitiveJacobiTwists.lean)

For a finite list of complex coefficients cₙ and e(t)=exp(2πit/b), put P(a)=Σ cₙ e(na) and τ=Σₐχ(a)e(a). Lean proves τ≠0 and, when b≡1 modulo 4, the exact identity

$$\sum_{a\bmod b}\chi(a)\,\frac{P(a)+P(-a)}2
  = \tau\sum_n \chi(n)c_n.$$

Reflection retains the part of the cusp integral used by the plus modular symbol. The equality applies to every finite coefficient sequence and passes to limits along any filter. If the reflected periods tend to s times the integer cusp scores, the twisted sums converge to sC_b/τ, where C_b is the integer sum of the scores weighted by χ. Thus s≠0 and C_b≠0 give a nonzero limit. [Fourier modes and Gauss sum](JacobiFourierPeriods.lean) · [Reflection and limit theorem](ReflectedTwistLimits.lean)

The new project reduction takes the Euler coefficients aₙ of the base curve y²=x³−4x from mathlib, uses cₙ=(aₙ/n)(m/(m+1))ⁿ, and sums over n<(m+1)². Two formal obligations remain for this route. The first identifies the limits of the reflected cusp polynomials with the normalized integer modular symbols, up to a nonzero common scale. The second deduces rational rank zero for the twist from a nonzero central limit. The project checker accepted the reduction and the proof connecting these two obligations. [Reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.lean) · [Fourier proof verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H3-verdict.json)

An independent finite-field replay uses a primitive b-th root of unity to check the Fourier modes and reflected sums with exact modular arithmetic. It covers all 251 twist parameters, including the frequencies divisible by a prime factor of the modulus. [Replay](verify_reflected_twist_limits.py)
