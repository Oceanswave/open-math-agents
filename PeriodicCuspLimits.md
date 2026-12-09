# Radial periods for every periodic weight

Let $a_n$ be the actual integer coefficients of the elliptic curve $y^2=x^3-4x$. For every positive modulus $b$ and function $w$ from the residues modulo $b$ to the complex numbers, Lean proves that
\[
\lim_{r\uparrow 1}\sum_{n\ge1}\frac{a_n}{n}w(n)r^n
\]
exists. At $r=m/(m+1)$, truncation to $n<(m+1)^2$ gives the same limit. In particular this constructs the periods for all additive characters, including imprimitive characters and even moduli. For the constant weight one, the result agrees with the positive real value computed in [the base-period proof](BasePeriodAtCusps.md).

The coefficient identity from [the Gaussian lattice proof](GaussianDiskCancellation.md) writes $a_n$ as the sum of $x$ over $x^2+y^2=n$, $x\equiv1\pmod4$ and $2\mid y$. With $L=4b$, partition the lattice into the $2b^2$ classes $(x,y)=(4u+1,2v)\bmod L$. On each class the weight is constant. Its heat series factors as $L$ times an odd translated theta kernel times an even translated theta kernel. At $t\downarrow0$ the odd factor decays faster than every power by the Hurwitz theta functional equation. The even factor is $O(t^{-1/2})$. Thus the full weighted heat series tends to zero. Termwise differentiation at positive $t$ identifies its negative with the derivative of the primitive having coefficients $a_n w(n)/n$. The primitive is Cauchy at zero by the mean-value estimate. The proof uses no translated-disk counting estimate.

The two reductions and their two completed first steps are in `project-even-tunnell/` with project-checker verdicts. They isolate the remaining identity between reflected cusp values and the continued-fraction table. This release proves existence of all those values. Equality with the full table and the subsequent analytic-rank implication remain open in this formalization.

The independent replay evaluates residue classes from a direct Gaussian sum at a positive split time and the integrated Poisson-dual sum below that time. For a class $(x,y)\equiv(X,Y)\pmod L$, its dual contribution at split time $T$ is
\[
\frac1L\sum_{(i,j)\ne(0,0)}
\frac{i\sin(2\pi iX/L)\cos(2\pi jY/L)}{i^2+j^2}
\exp\!\left(-\frac{\pi^2(i^2+j^2)}{L^2T}\right).
\]
Two split times give matching values for 431 classes across 26 moduli. Their finite Fourier transforms reproduce 431 reflected table entries and 92 Hecke relations to the numerical tolerances in `verify_periodic_cusps.py`. These empirical comparisons are separate from the kernel proof of convergence.
