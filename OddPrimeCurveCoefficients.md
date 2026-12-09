# Odd prime-power coefficients and the finite square identity

For the rational curve $E:y^2=x^3-4x$, Lean now computes the coefficients of mathlib’s $E.\mathrm{LFunction}$ at every odd prime power. Write $N_p$ for the number of solutions of $y^2=x^3-4x$ over $\mathbb F_p$, including the point at infinity. Then $a_p=p+1-N_p$ and

$$
a_{p^0}=1,\qquad a_{p^{r+2}}=a_p a_{p^{r+1}}-p a_{p^r}.
$$

This gives $a_3=0$ and $a_5=2$, the two coefficients used in the level-64 period equations. Mathlib defines its local factor using a chosen minimal curve. The proof lifts its change of variables to the valuation ring, reduces the change modulo the prime and constructs the resulting bijection on points. This includes residue characteristic three. [Prime-power theorem](OddPrimeCurveCoefficients.lean) · [Integral change for the short equation](IntegralShortCurveChange.lean) · [Point-count invariance](AffineChangeCardinality.lean)

For all 251 parameters in the even Tunnell filter, Lean also joins the eight arithmetic proofs under one common normalized modular-symbol sum $C_b$. Let $A_b$ and $B_b$ count signed integer representations of $b$ by $4x^2+y^2+32z^2$ and $4x^2+y^2+8z^2$, respectively. The resulting theorem proves $2C_b=(2A_b-B_b)^2$ directly for that sum. Each value is positive. The 251 inputs comprise 238 primes and 13 semiprimes. [Arithmetic assembly](CompleteTwistArithmetic.lean) · [Square identity](TunnellModularIdentity.lean) · [Integer replay](verify_odd_prime_coefficients.py)

The remaining analytic step on this route is to connect these finite sums to the central twist values and deduce finiteness of the corresponding groups of rational points.
