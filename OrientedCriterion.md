# An exact test for nine fixed points

Let $F$ be Minkowski’s question-mark function. At the first Stern–Brocot row $n$ containing a reduced fraction $r=p/q$ strictly between $5/12$ and $3/7$, choose the neighboring vertex on the right if $F(r)>r$, and on the left otherwise. Let $d$ be that neighbor’s denominator, and set
\[
  z=q^2|F(r)-r|,\qquad M=q^2/2^n,\qquad \theta=d/q .
\]

**There are at least nine fixed points if and only if** at some such fraction there is a real $0<v\le1$ satisfying
\[
 z+M F\!\left(\frac{v}{1+(1-\theta)v}\right)<v .
\]
For necessity one may take $v=1/(\theta+k)$ for a positive integer $k$. At that choice the argument of $F$ is $1/(k+1)$ and its value is exactly $2^{-k}$. For sufficiency the exact question-mark formula in the adjacent Farey interval gives a crossing of the diagonal at distance at most $v/q^2$ from $r$. The seed endpoint signs and reflection then give nine distinct fixed points. [Exact equivalence](ExactOrientedCriterion.lean) · [One-sided displacement formula](OrientedRationalBarrier.lean)

The following thresholds give four sufficient tests. In every row the hypotheses include $z\le132/1073$.

| Upper bound on $\theta$ | Upper bound on $M$ that forces nine |
|---:|---:|
| $1/4$ | 2.572814263050 |
| $1/2$ | 2.169849747838 |
| $3/4$ | 1.797531860674 |
| $1$ | 1.505850667656 |

The decimals are exact rationals. For each row the proof evaluates $F$ at one explicit rational input and uses monotonicity to cover the whole angular interval. [Formal thresholds](OrientedProbeAudit.lean)

Conversely, failure of the five-point conjecture forces some reduced $p/q$ between $5/12$ and $3/7$ with
\[
 q>2^{18{,}293{,}230},\qquad q^2|F(p/q)-p/q|<132/1073 .
\]
This improves the earlier numerator threshold $242/1967$. It imposes no upper bound on $M$ at that fraction. The proof tests a descendant with binary path `100001111` together with three existing neighbors in the confined angle interval. All 16 possible sign combinations give infeasible linear inequalities. [Descendant and witness proof](DescendantProbeFloor.lean)

The independent replay reconstructs all 16 obstructions, evaluates all four rational probes by the Euclidean algorithm, and checks 57,851 reciprocal fan identities. The outstanding question is whether any fraction in the seed satisfies the exact test. [Replay](verify_oriented_criterion.py)
