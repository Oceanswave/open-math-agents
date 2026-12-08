# The finite even Tunnell step

The project checker accepted [a reduction of the even Tunnell step](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.lean) and [a proof of its finite-height case](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H3.lean). The two remaining cases ask for an obstruction at arbitrarily large heights, separately for 238 primes and 13 semiprimes. This concerns an alternative route to the already established fourth-power minimum.

For positive integral $b$, a rational right triangle of area $2b$ exists if and only if there are coprime integers $0<u<v$ for which $2buv(v-u)(v+u)$ is a square. The forward map takes the half-angle slope $t=d/(a+c)$, for legs $a,d$ and hypotenuse $c$, and writes it in lowest terms. The reverse map recovers positive rational sides. [Parametrization in Lean](PrimitiveTriangleQuartic.lean)

The parent reduction counts signed representations by $4x^2+y^2+32z^2$ and $4x^2+y^2+8z^2$ for $b ≤ 10{,}000$. Using its proved coefficient table and exclusions gives exactly 251 unbalanced parameters. The list contains 238 primes and 13 semiprimes. Its first entry is 41 and its last is 9929. [Equivalence with the parent's full hypothesis](TunnellParameterCensus.lean) · [Coefficients and largest prime divisors](height-rows.json)

For each listed $b$, let $p$ be its largest prime factor. Squarefreeness forces $p$ to divide $2uv(v-u)(v+u)$. If $v ≤ p$, this implies either $v=p$ or $u+v=p$. Testing the two lines gives 1,764,792 nonsquares, even allowing noncoprime $u,v$. Thus any hypothetical rational triangle in the remaining cases must have half-angle denominator larger than $p$. [Divisibility argument](QuarticPrimeHeight.lean) · [Lean certificate](AllPrimeHeightLines.lean) · [Independent integer replay](verify_even_tunnell_height.py)

[Reduction verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1-verdict.json) · [Finite-height proof verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H3-verdict.json)

