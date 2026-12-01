# Sharp coercivity and a seven-site bound on the change of bias

For every fixed sum probability $p>1919694570033/10816559041283\approx0.17747738099577$, the prefix arithmetic mean in the randomized Pascal triangle tends to infinity almost surely and in expectation. This follows from the existing [four-site certificate at 71/400](interval-1775.md) with two changes to the estimates on a whole row. Biases at or below this endpoint remain unresolved by this result.

Let $P$ be the certified four-site potential, $\Phi$ its sum over the zero-padded row, and $S$ the row's ordinary mass.

## Sharp lower bound on a row

Write $D(a,b,c,d)=a+d-b-c$. Summing $D$ across windows gives zero because each entry occurs once in each position. For the published integer coefficients the normalized minimum of $P+200000000D$ over nonnegative windows of sum one is $892376151/2$. The exact check tests the same 45,205 extreme rays as the original potential. Its absolute linear forms have identical break planes after the linear adjustment. Hence $\Phi\ge1784752302S$. This coefficient is sharp. For a row of $n$ ones, the $n-3$ interior windows all have value $P(1,1,1,1)=1784752302$, and the remaining six nonzero windows contribute a bounded total as $n$ increases. The same lower bound holds in expectation per site for a translation-invariant row of finite mean, since the expected balancing term is zero.

## Increasing one child

One child occurs in four overlapping windows contained in seven consecutive sites. Fix a strict ordering of those seven entries. In each window write the ordered coordinates as cumulative sums of four positive increments. A linear form with coefficients $f$ becomes one whose coefficients are the successive suffix sums of $f$ in that order. Its sign on the increment orthant determines its contribution to the derivative in each original coordinate. The checker maximizes each component on the resulting chambers by the [extreme-ray calculation](coupling.md).

For each of the $7!$ orderings, add the four bounds for the shared coordinate in its four window positions. Their maximum is $6490113900$. A coordinate segment in general position is a finite union of pieces with these linear slope bounds. Continuity gives the same bound for arbitrary entries, including ties and zeros. Changing one child by $d\ge0$ therefore increases total row potential by at most $6490113900d$.

## Transfer to the smaller bias

Use $M=1784752302$, $L=6490113900$, $q=71/400$, $r=10001/10000$, and $A=(q-p)L/(1-p)$. Couple the child coins and change them one at a time. The row slope bound gives the same comparison as in the [corrected-potential argument](coupling.md). Thus $\Phi-AS$ grows in expectation by a factor at least $(rM-2A)/(M-A)>1$ whenever $p$ lies strictly above the displayed endpoint and $p\le q$. The earlier certificates cover $p\ge q$.

For a stationary row of finite positive mean $m$, take $N$ consecutive windows. Apart from at most six boundary child positions, every changed child contributes to all four windows and obeys the seven-site bound. The old sum of coordinate slope bounds gives a uniform estimate for the boundary positions. Their total expected cost is $O(m)$ since each child change is bounded by twice a parent. Divide by $N$ and take the limit. Stationarity gives $(r-1)M m\le A m$, contradicting the same strict threshold. The [stationary-law argument](../sample-paths.md) then gives almost-sure divergence of the prefix means.

Run `python3 row_constants.py p01775 -100000000` from this directory to check both improved constants with exact arithmetic. The second argument displaces the endpoint and interior coefficients, which enter the potential with a factor of two. The [Lean proof](../lean/PascalBiasCoupling.lean) checks cancellation of the balancing term and the strict growth-factor arithmetic.
