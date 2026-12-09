# Ordinary convergence of the twisted series with a quantitative tail

Let $a_n$ be the L-series coefficients of $y^2=x^3-4x$. For every positive odd integer $b$, the ordinary partial sums of $\sum_{n\ge1}(n/b)a_n/n$ converge. Their error at cutoff $N$ is $O_b(N^{-1/6})$. The ordinary series at a complex argument $s$ also converges when $\operatorname{Re}(s)>5/6$. Lean derives both conclusions from a single translated half-disk estimate. Iosevich and Wyman prove that estimate. Its analytic proof is the remaining external input to this formalization. [Quantitative central limit and half-plane theorem](QuantitativeTwistLimit.lean) · [Iosevich–Wyman, Theorem 1.9](https://arxiv.org/html/1909.11844#S1.Thmtheorem9)

Fix $L=4b$. For a residue pair $r=(a,d)\bmod L$, let $P_r(N)$ be the sum of $\max(x,0)$ over integer points $(x,y)$ in that class with $x^2+y^2\le N$. Reflecting in the vertical axis gives the signed first-coordinate sum in the class exactly as $P_r(N)-P_{(-a,d)}(N)$. The Gaussian normalization and the Jacobi weight both depend only on the class. Hence the twisted coefficient sum through $N$ is a finite weighted sum of these differences. Lean checks this identity for every cutoff, including classes where the Jacobi symbol vanishes. [Reflection involution](ReflectedGaussianFibers.lean) · [Periodic weights and finite identity](PeriodicGaussianWeights.lean)

For fixed $L$, Theorem 1.9 applied to the translated unit lattice at radius $\sqrt{N}/L$ gives

$$P_r(N)=\frac{2}{3L^2}N^{3/2}+O_L(N^{5/6}).$$

The two reflected classes have the same main term. Subtracting and summing the errors bounds the twisted coefficient sum by $O_b(N^{5/6})$. [Cancellation and partial sums](HalfDiskCentralLimit.lean)

For a complex sequence with zero initial coefficient and partial sums $O(N^r)$, where $0\le r<1$, summation by parts and integration of $t^{r-2}$ bound the tail of its central series by $O(N^{r-1})$. Lean checks the improper-integral comparison and identifies the resulting constant as the limit of the ordinary partial sums. At $r=5/6$ this gives the claimed error. [Quantitative Abel theorem](AbelIntegralTail.lean)

The project checker accepted the reduction to the translated estimate and the proof of the finite fiber identity. The independent replay checks every residue pair for eight moduli and eight cutoffs, followed by 8,192 exact finite Abel identities. [Checker verdicts and native sources](project-even-tunnell) · [Independent replay](verify_reflected_half_disks.py)
