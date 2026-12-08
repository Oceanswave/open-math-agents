# Noncongruence of twice a prime congruent to nine modulo sixteen

The project checker accepted a proof that, for every prime `p ≡ 9 (mod 16)`, no rational right triangle has area `2p`. This is Theorem 2.1 of B. B. Lur'e and A. M. Poretsky (2018). The [original paper](https://www.mathnet.ru/php/archive.phtml?jrnid=znsl&option_lang=eng&paperid=6616&wshow=paper) gives an elementary descent. The [Lean theorem](PrimeNineModSixteen.lean) proves noncongruence unconditionally and applies without any height bound.

In the even Tunnell branch of MO 191889, 151 of the 238 prime parameters have this residue. This leaves 87 prime parameters, all congruent to one modulo sixteen. The [project submission and its verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2-verdict.json) certify the universal integral theorem. The [parent reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) applies it to the family of ordered quartics.

Take a primitive half-angle parameter `u/v` with opposite parity. The four integers `u, v, v−u, v+u` are pairwise coprime, and their squarefree parts multiply to `2p`. Both outer terms are odd and congruent to one modulo eight. This forces `v` odd and leaves four possibilities for the position of `p`. [Squarefree assignments](PrimeKernelAssignments.lean)

When `p` belongs to `u`, write `v=y², v−u=z², v+u=w²`. The new parameter `(w−z)/(w+z+2y)` again solves the integral equation after reduction to lowest terms. Its denominator is strictly smaller than `v`. Thus this case cannot occur for a minimal denominator. [Descent and normalization](PrincipalPrimeDescent.lean)

The three other cases yield the quartics `r⁴+s⁴` or `r⁴+4s⁴±12r²s²`, each equal to `p` times a square. Prime divisors of the square root admit a square root of two modulo that prime. The resulting congruences force `p ≡ 1 (mod 16)`, except in the negative-sign case with both parameters odd. That case factors into two coprime integers congruent to seven modulo eight. At least one would have to be a square. [Quartic obstructions](DiagonalPrimeObstructions.lean) · [Odd negative case](OddNegativeQuartic.lean) · [Independent checks](verify_prime_nine_descent.py)

