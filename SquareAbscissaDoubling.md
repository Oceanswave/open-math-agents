# A rational triangle gives infinitely many rational points

For a positive rational area N with odd 2-adic valuation, a rational right triangle of area N gives infinitely many distinct rational x-coordinates on the curve `y² = x(x² − N²)`. This applies to every area `N = 2b` with `b ≡ 1 (mod 8)` in the modular-symbol reduction. [Lean proof](SquareAbscissaDoubling.lean)

For legs a and d and hypotenuse k, start with `x=(k/2)²` and `y=k(a²−d²)/8`. On the curve, tangent doubling yields a point with abscissa `z=((x²+N²)/(2y))²`. Both abscissae are rational squares. Write v for the 2-adic valuation. Since v(x) is even and v(N) is odd, v(x²+N²) and v(x²−N²) both equal the smaller of 2v(x) and 2v(N). The curve equation and doubling formula give

$$v(z)=\min(2v(x),2v(N))-2-v(x)\le v(x)-2.$$

The starting point and every subsequent point have positive square abscissa. The valuation inequality gives a new abscissa after every doubling. In Lean, assuming only finitely many abscissae exist produces one of smallest valuation among positive square abscissae, contradicting this inequality. [Independent rational replay](verify_square_doubling.py)

The project checker accepted the reduction from the analytic obstruction to finiteness of the rational abscissae and the proof of the triangle implication. The remaining formal obligation is to derive finiteness from a nonzero normalized modular-symbol sum. The written argument uses the quadratic-twist formula and the Coates–Wiles theorem. [Project reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.lean) · [Triangle-step verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H2-verdict.json) · [Central values](EvenTwistSymbols.md)

