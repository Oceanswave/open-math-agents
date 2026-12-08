# How frequently a reversed edge forces small rational displacements

At row m, write p/q for Farey vertex j and G = j q − 2ᵐ p. Call the row occupied when some vertex in (5/12,3/7) satisfies

    m+2 < q+2^q     and     29(qG)² < (2ᵐ)².

The second condition says that q²|?(p/q) − p/q| < 1/√29. The first condition ensures that every fixed finite set of denominators eventually drops out of the count. Let A(N) count occupied rows from 0 through N, counting each row once.

If there is a reversed edge at row n, then for every N ≥ max(6300,n+5),

    N < 500(n+4) + 1000 A(N).

In particular the lower asymptotic density of occupied rows is at least 1/1000. If N − 1000 A(N) is unbounded above, the question-mark function has exactly five fixed points on [0,1]. Establishing this sparsity condition for the actual rows remains open.

To prove the bound, continue a reversed edge to row N. The continuant bound gives more than N/100 binary digits in runs of length at least five. A run of length r ≥ 5 contains r−4 overlapping windows of length five, so at least one fifth as many windows occur as there are digits in those runs. Each window wholly after the initial edge forces the strict integer test at its starting row or its ending row. Any row can be charged by at most two windows. At most n+4 end positions precede the first complete window of the descent.

[Frequency inequality and five-point corollary](PositiveDensityReversalRows.lean) · [Run counting](FiveWindowFrequency.lean) · [Independent checks](verify_density_reversal_rows.py)

