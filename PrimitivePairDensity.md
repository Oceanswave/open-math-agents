# Density among positive coprime pairs

Choose a pair uniformly from the coprime ordered pairs $1\le x,y\le H$. The probability that $x^4+y^4$ is powerful tends to zero as $H$ tends to infinity. This uses the same positivity and coprimality conditions as the minimum problem. Both the numerator and denominator in the limit are actual finite cardinalities. [Conditional-density theorem](PrimitiveQuarticDensity.lean)

At least $H^2/4$ of the ordered pairs in every such box are coprime. To see this, send a noncoprime pair to its gcd $d$ and the two quotients. For a given $d\ge2$ there are at most $\lfloor H/d\rfloor^2$ possibilities. The reciprocal-square sum beginning at $d=2$ is at most $3/4$ by retaining $1/4$ at $d=2$ and bounding $1/d^2$ by $1/(d-1)-1/d$ for $d\ge3$. [Finite lower bound](PositiveCoprimeBoxes.lean)

Every powerful pair in this positive box is present in the unrestricted box with coordinates $0,\dots,H$. Therefore, for $H\ge1$, the conditional proportion is at most 16 times the unrestricted proportion at $H+1$. The latter tends to zero by the split-prime sieve. [Unrestricted density theorem](PowerfulPairDensity.md) · [Finite checks](verify_primitive_density.py)

