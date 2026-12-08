# Eight dyadics and an integer test for additional fixed points

Let F be Minkowski’s question-mark function and write y=J/M with M=2ⁿ, n≥2 and 0<J<M odd. Write S=M|F(y)−y|. The following eight dyadics have displacement equal to an inverse power of two.

| Lower point | Reflected point | Absolute displacement | S |
| --- | --- | --- | --- |
| 1/4 | 3/4 | 1/8 | 1/2 |
| 3/8 | 5/8 | 1/16 | 1/2 |
| 7/16 | 9/16 | 1/64 | 1/4 |
| 27/64 | 37/64 | 1/512 | 1/8 |

**Any ninth such dyadic anywhere in [0,1] would give at least nine fixed points and a Liouville fixed point in (0,1/2).** Its exponent would exceed 11,432,464. The three dyadics 0, 1/2 and 1 have zero displacement.

More generally write the absolute displacement in reduced form D/2ᴺ with D odd. Any point outside the table with D≤2^⌊2n/5⌋ gives the same conclusion. Through exponent 11,432,464 the table contains every example meeting this bound. [Global implication](GlobalNumeratorCriterion.lean) · [Exact finite classification](EightDyadicUnits.lean)

There is an integer test which avoids evaluating F. Let s be Stern’s diatomic sequence, with s(0)=0, s(1)=1, s(2k)=s(k) and s(2k+1)=s(k)+s(k+1). Define R=J s(M−J)−(M−J)s(J). Then |R|=1 precisely when the displacement is an inverse power of two. More generally, whenever S≤1 the exact identity |R|=s(D) holds. These are whole-interval statements at all exponents n≥2. Finding another unit determinant suffices to disprove the five-fixed-points conjecture. The existence of one remains open. [Determinant criterion](GlobalSternUnits.lean)

## Where small displacements can occur

At level m=n−1 use the dyadic parent with index i=(J−1)/2. Its Farey endpoints a/b and c/d give two integer weights U=Mc−Jd and V=Jb−Ma. The condition S<1 is equivalent to both weights being positive, and S<1/2 is equivalent to U<2V and V<2U.

At level eight exactly eight parent cells still have overlapping dyadic and Farey intervals. Four lie strictly within the two seed intervals (5/12,3/7) and (4/7,7/12). The others touch 0, 1/2 or 1. In a cell touching one of these three points only the child adjacent to that point can continue, and its weights stay unbalanced. An overlapping child always has an overlapping parent. Induction therefore puts the entire parent of every S<1/2 return of exponent n≥9 inside a seed interval. The reduced numerator estimate gives S<1/2 for n≥6 when D≤2^⌊2n/5⌋. Reflection and the earlier [single-seed criterion](DyadicDisplacementNumerators.md) now give the global implication. [Pruning induction](GlobalReturnPruning.lean) · [Cusp indices](GlobalCuspIndices.lean) · [Numerator estimate](AllDyadicNumerators.lean)

## Complete classification through exponent 11,432,464

Fold the numerator to u=min(J,M−J). Then S<1 exactly when at least one of the following holds.

- u=1 or 2(u+1)=M. These are the immediate dyadic neighbors of 0, 1/2 and 1.
- The pair (n,u) equals (5,13), (6,27), (10,431), (11,861), (15,13775) or (17,55099).

This gives 45,729,862 distinct reduced dyadics with S<1 over the stated range. There are two cusp points at exponent 2 and four at every later exponent, plus twelve points from the six listed pairs and their reflections. Only four points have S<1/2. The minimum 1/8 is attained precisely at 27/64 and 37/64. The next value is 1/4, attained at 7/16 and 9/16. [Full return classification](GlobalReturnCensus.lean) · [Extremal values](GlobalMinimumStep.lean)

The independent [integer replay](verify_global_dyadic_returns.py) evaluates all 65,534 reduced dyadics of exponents 2 through 16 by the Euclidean algorithm. It finds 68 with S<1 and checks the determinant formula and the eight pure steps. The [project checker verdicts](project-global-coordinates) cover the reduction, the localization to the reflected seed intervals, and the small levels. The exclusion of a balanced pair at every depth inside the lower seed remains open.

