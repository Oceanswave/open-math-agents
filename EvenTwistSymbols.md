# Central values for 251 quadratic twists

Every one of the 251 squarefree parameters $b$ left by the finite even Tunnell test has a nonzero central $L$-value for the congruent-number curve $y^2=x^3-(2b)^2x$. Two exact computations agree for all 238 prime parameters and all 13 semiprimes. By the Coates–Wiles theorem for curves with complex multiplication, each curve has rational rank zero. A rational right triangle of area $2b$ would give a rational point of infinite order. This settles the finite noncongruence assertion by published mathematics. The project checker accepted the reduction to this method. Its formal arithmetic census and its formal implication from nonvanishing to noncongruence are separate proof obligations. [Coates–Wiles](https://doi.org/10.1007/BF01402975) · [Project verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2-verdict.json)

We use the single level-64 curve $E:y^2=x^3-4x$. Each $b$ is a positive fundamental discriminant coprime to 64. Its quadratic character is the Jacobi symbol $\chi_b(a)=(a/b)$. If $\phi^+$ is the positive modular symbol of $E$ in PARI’s period normalization, then the following exact integer sum is a nonzero multiple of the central value precisely when that value is nonzero.

$$C_b=4\sum_{a=0}^{b-1}\chi_b(a)\,\phi^+\big([a/b]-[\infty]\big).$$

The 251 values have the following multiplicities.

| $C_b$ | 32 | 128 | 288 | 512 | 800 | 1,152 | 1,568 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Parameters | 96 | 68 | 42 | 28 | 10 | 4 | 3 |

PARI/GP obtains the symbol from the curve and evaluates the cusp divisors directly. A separate implementation decomposes each path into successive continued-fraction convergents and computes the character from quadratic residues of the prime factors. Both use exact integer or rational arithmetic. [PARI modular-symbol normalization](https://pari.math.u-bordeaux.fr/dochtml/html-stable/Modular_symbols.html#msfromell) · [PARI replay](all_even_twists.gp) · [Integer replay](verify_even_twist_archive.py) · [All 251 values](even-twist-symbols.json)

There are 96 projective classes at level 64. The formal proof verifies the two-term and three-term Manin relations and the plus symmetry on every primitive residue pair modulo 64. It also proves that 95 selected integer relations and the normalization $4\phi^+([0]-[\infty])=2$ determine the 96 rational coordinates uniquely. The selected equations use the Manin relations, the plus symmetry, and eigenvalues $a_3=0$, $a_5=2$. A separate computation derives the Hecke rows from their actions on rational cusps and checks that these rows have rank 95 modulo 101. Lean verifies the Jacobi-symbol implementation and exact initial batches of the sums. The identification of the formal symbol with the analytic central value remains outside the Lean proof. [Manin relations and Jacobi proof](EvenTwistSymbols.lean) · [Rational uniqueness of the normalized table](NormalizedEvenSymbol.lean) · [Hecke reconstruction](verify_even_hecke_relations.py)


