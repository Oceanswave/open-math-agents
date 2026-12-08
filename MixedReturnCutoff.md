# How far a repeated return word can persist

Suppose a fixed local extremum of Minkowski’s question-mark displacement lies in the lower half. Consider a tail starting at binary position $T$ where every factor shorter than the current Farey denominator sum $L=m+n$ has one of the two allowed zero counts. For every delay $D$, the central factor appears at a relative position $b$ between $D$ and $D+L-1$. Lean constructs the sequence $A_i$ of all successive appearances from $b$. Its gaps are the two parent denominators. [Return schedule](RauzyScheduledReturns.lean)

For an expanding mixed pair, suppose the binary suffix before the pair is at most the suffix after it whenever the labels start $1,0$. Then label $0$ is isolated after an absolute position strictly less than **$2(T+D)+4L+C_x$**. The contracting case reverses the suffix inequality and isolates label $1$. The constant $C_x$ depends on the fixed contact and works for all admissible tails and Farey steps. [Cutoff theorem](RauzyMixedCutoff.lean)

Two facts give the bound. Different labels agree through the first $L-2$ digits of the central factor and have opposite next digits. Thus the suffix order forbids 100 in the expanding case and 011 in the contracting case. A leading run of the target label of period $q$ would give consecutive identical blocks. Comparing the assumed badly approximable contact with the rational obtained by repeating one block bounds the length of that leading run. Once the opposite label appears, the forbidden triple rules out consecutive target labels. [Repetition bound](ReturnLabelSecants.lean) · [First-change estimate](RauzyLabelCutoff.lean)

## The margin in the geometric comparison

For the two parent matrices, let $t$ be the trace of their mixed product, and $g$ its gain on a pair of rays in the Perron intervals. The Fricke identity bounds $t^2-8<g^2<t^2$. Since a square cannot equal 8 modulo 16, the expanding case has $t^2\ge 2^L+9$. Both cases then have a full unit of clearance from $2^L$ in squared gain. [Buffered trace inequality](MixedTraceBuffer.lean)

If the prior context has an initial positive matrix followed by $L+2$ positive blocks, this clearance survives replacement of the reference row direction by any row direction in the same projective image. Indeed the multiplicative distortion of the gain is at most $1+4^{-(L+2)}$ in either direction. For blocks of six bits, the required context length is at most $6(L+3)$ when each block contains both symbols. At an actual fixed local maximum, two expanding endpoint gains force the required increasing suffix order. Two contracting endpoint gains force the decreasing order. [Finite-context estimate](MatchedPastReturnGain.lean) · [Ordering at actual fixed maxima](EventualReturnOrdering.lean)

The cutoff is conditional on the local digit counts and the indicated orders. Applying it through all Farey steps still requires placing the actual return matrices and rays in the reference intervals and controlling the accumulation of cutoffs. The original five-fixed-points conjecture remains open.

An independent integer check covers 57,088 short return schedules, 142,720 strict suffix comparisons and 1,970 finite cases of the first-change estimate. [Reproduction script](verify_mixed_return_cutoff.py)

