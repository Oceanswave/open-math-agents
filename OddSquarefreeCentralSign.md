# The central sign of every odd squarefree twist

For the primary Gaussian lattice series of \(y^2=x^3-4x\), the radial central value of the Jacobi twist by every positive squarefree \(b\equiv3\bmod4\) is **exactly zero**. Combined with the positive-sign formula already proved, this determines which central-value formula applies to every odd squarefree modulus. Whenever the ordinary central partial sums converge, their limit has the same value. [Sign theorem and ordinary limit](OddSquarefreeCentralSign.lean)

Put \(c=\pi/(4b)\). For \(b=4k+3\), an additive phase modulo \(4b\) splits into a fourth-root phase with negative frequency and a phase modulo \(b\) with multiplier \(k+1\). Summing the primary lattice classes leaves \(2b\,i^{-z_1}\chi_b(z_1^2+z_2^2)\) at frequencies with \(z_2\) even. Every coefficient with \(z_2\) odd vanishes. Reflection in the first coordinate changes the sign of the linear lattice weight. Poisson summation therefore gives
\[
 H(s)=-(c/s)^2H(c^2/s).
\]
The derivative of \(P(s)-P(c^2/s)\) vanishes, where \(P'(s)=-H(s)\). Evaluating at \(s=c\) shows that \(P(s)=P(c^2/s)\). As \(s\) tends down to zero, the right side tends to zero at infinity. [Residue transform](NegativeTwistTransform.lean) · [Heat reflection and radial limit](NegativeTwistCentralZero.lean)

An independent computation verified 4,844 Fourier coefficients against the predicted sign in exact cyclotomic rings for 18 squarefree moduli. It includes 2,292 even-frequency values and 2,552 odd-frequency cancellations. The proof for all moduli is symbolic. [Verification script](verify_negative_twist_sign.py) · [Counts](negative-sign-results.txt)
