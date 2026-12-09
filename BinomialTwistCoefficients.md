# Central binomial coefficients determine every split-prime trace

Let $a_n$ be the actual L-function coefficients of $y^2=x^3-4x$. For each prime $p=4m+1$, $a_p$ is the centered residue of $\binom{2m}{m}$ modulo $p$. For example, at $p=13$ the binomial coefficient is 20, whose centered residue is $-6$. Together with the inert and bad prime formulas, this removes finite-field point counting from the computation of the entire coefficient sequence. [Congruence proof](SplitTraceBinomial.lean) · [Exact integer trace](ExactSplitPrimeTrace.lean)

The proof writes the quadratic character as a power in the prime field and sums the binomial expansion. Only the exponent $p-1$ contributes. If $i^2=-1$, then $(1+i)^4=-4$, giving $(-4)^m=1$ by Fermat’s theorem. The Hasse bound recovers the unique centered integer for $p\ge17$. The two smaller split primes are checked directly.

At every split prime, $a_{p^e}$ reduces to $\binom{2m}{m}^e$ modulo $p$ and is nonzero for every $e$. Applying the inert-prime recurrence and multiplicativity now proves an equivalence for *every* $n$. The coefficient $a_n$ is nonzero exactly when $n$ is odd and can be written as a sum of two integer squares. [Exact support theorem](ExactCoefficientSupport.lean)

## The remaining central convergence question

For a fixed Jacobi twist, write $c_n=(n/b)a_n$ and $S_b(N)=\sum_{n\le N}c_n$. An estimate $S_b(N)=O_b(N^r)$ for some $0\le r<1$ would prove ordinary convergence of $\sum c_n/n$. More generally the Lean theorem proves ordinary convergence of the Dirichlet series throughout $\operatorname{Re}(s)>r$. It applies Abel summation to the unweighted coefficient sums. The required cancellation estimate remains open here. The project checker accepted the reduction to that estimate and the unconditional analytic implication. [Abel summation proof](OrdinaryDirichletLimit.lean) · [Reduction verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1-verdict.json) · [Analytic proof verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2-verdict.json)

The independent replay checks centered binomial traces against point counts, the support equivalence through $n=8192$, and exact finite summation by parts at six cutoffs for each of the 251 parameters in the earlier modular-symbol calculation. [Replay](verify_binomial_twist_coefficients.py)
