# What a sixth fixed point would force

If the Minkowski question-mark function has more than five fixed points on [0,1], there is a fixed point x in (5/12, 3/7) with infinitely many reduced approximants p/q in that same interval satisfying

    |?(p/q) − p/q| < |x − p/q| ≤ 117150/(632461 q²).

The proof also controls the row where an approximation occurs. Starting with a reversed adjacent edge at row n, for every T there is a descendant at a row m with T < m ≤ 100000(n+T+100) whose larger Farey denominator is at least 781/150 times the smaller one. At that edge one endpoint meets the displacement bound. The threshold for the bare displacement is strict.

## How to check a row interval

At row m, let p/q be vertex j, whose image is j/2^m. Test the following three integer conditions.

1. The vertex lies strictly between 5/12 and 3/7.
2. Its denominator satisfies m+2 < q+2^q.
3. It satisfies 632461 q |j q − 2^m p| < 117150 · 2^m.

Any reversed edge at row n forces a hit in every band T < m ≤ 200000T for T ≥ n+100. Consequently, arbitrarily late bands with no hits would prove the five-point conjecture. The proof leaves the existence of such clear bands open.

## Why the row bound holds

A sufficiently long reversed descent must contain five identical consecutive branch choices. Enumerating the two matrix columns of each ten-bit word shows that a final run of five under the 781/150 ratio bound forces either five opposite preceding bits or one exceptional ten-bit word in each orientation. The exceptional word forces the earlier ratio above 26/5. Tracing that inequality backwards forces alternating exceptional words, hence period twenty. After excluding that case, the ordinary alternating five-bit blocks force period ten. A reversed Farey interval cannot shadow either mixed periodic rational for arbitrarily many repeats. The proof combines the two explicit repetition limits with the finite bound for locating five identical bits.

[Kernel proof of simultaneous approximation](BoundedSimultaneousRationals.lean) · [Finite-band implication](SparseReversalWindows.lean) · [Quantitative descent](BoundedReversalRatio.lean) · [Independent integer checks](verify_bounded_ratio_windows.py)

