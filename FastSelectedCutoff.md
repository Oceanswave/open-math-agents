# When the digit-count cutoff advances by an additive amount

Suppose an interior nondyadic fixed point is a local maximum of the question-mark displacement. Take its common irrational zero frequency α, the trace-selected Farey parents with lengths m,n, and their mediant word of length L=m+n. Write e for the logarithm of its larger eigenvalue divided by 2^(L/2), meaning e=log(λ/2^(L/2)). Let a be the length of the parent replaced at this stage.

There is a single starting index N for the following implication. Suppose T≥N and all words starting at or after T have the rounded α zero counts for lengths below L. If an integer j≥0 satisfies

$$
6(j+1)+1<a,\qquad 2/4^j<|e|,
$$

then T+6(j+1)+1 is a valid cutoff for **every length below the next mediant length**. [Cutoff theorem](FastSelectedCutoff.lean)

A forbidden word would have a palindromic center with the same central digits as the lower Christoffel word. On the actual fixed-point orbit the blocks to its left and right match the reverse and forward center prefixes. Both competing swaps have the mediant trace. Each full group of six digits contains both symbols, so matching 6(j+1) digits gives a matrix with off-diagonal product A≥4^j. Its distortion contributes at most 4/A in log scale, while the signed eigenvalue contributes 2|e|. The strict comparison contradicts the necessary swap inequality at the maximum. [Actual two swaps](RealizedForbiddenSwap.lean) · [Christoffel trace identity](ForbiddenChristoffelTrace.lean) · [Logarithmic comparison](TraceTestFromLogGap.lean) · [Window legality](FastRecordObstruction.lean)

Lean also gives an absolute rate bound of 1/(4·2^b) for each parent of length b. During consecutive updates the positive correction is below three quarters of either parent's rate magnitude. These estimates apply even when one parent rate is very small. [Parent rate gap](TraceRateGap.lean) · [Rate change in a run](TraceRunDrift.lean)

Independent integer tests certify the additive bound for 19 of the first 26 stages, through length 82,725. The largest certified increment in this sample is 67. Stages outside the test use the previously proved bound 2T+18L+C. The remaining fixed-contact question asks how the successive cutoffs compare to the lengths at unbounded stages. [Verifier](verify_selected_cutoffs.py)

