# Rational torsion on the even congruent-number twists

Let $N$ be a positive rational number with odd 2-adic valuation. On the elliptic curve $E_N:y^2=x^3-N^2x$, every rational point with nonzero ordinate has infinite order. The entire rational torsion subgroup consists of the point at infinity and the points $(0,0),(N,0),(-N,0)$. Lean proves the statement for the actual group of nonsingular points in mathlib. [Torsion classification](EvenTwistTorsion.lean)

For $P=(x,y)$ with $y\ne0$, the tangent formula gives

$$x(2P)=\left(\frac{x^2+N^2}{2y}\right)^2>0.$$

Let $v=v_2$. Whenever $v(x)\ne v(N)$, the curve equation and the nonarchimedean valuation give

$$v(x(2P))=\min(2v(x),2v(N))-v(x)-2.$$

After the first doubling the abscissa is a positive square, so its valuation is even and differs from $v(N)$. From then on, each doubling drops the valuation by at least two. If $P$ had finite order, its finite cyclic subgroup would contain a positive square abscissa of least valuation. Doubling that point contradicts minimality. Points with zero ordinate double to the point at infinity. [Discriminant, tangent formula and valuation identity](TwistGroupDoubling.lean)

For the project parameters $N=2b$ with $b\equiv1\pmod8$, the project checker accepted a reduction asking whether a nonzero normalized character sum forces all rational points to be torsion. It also accepted the algebraic implication from that assumption to the exact three rational abscissae. The formal analytic implication remains open. [Project reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.lean) · [Torsion proof and verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H2-verdict.json)

An independent height-box enumeration on 40 twists found 136 rational points with nonzero ordinate, including 76 with negative abscissa. Four exact tangent doublings of each point verified the stated formulas. [Independent replay](verify_even_twist_torsion.py)

