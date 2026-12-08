# A sharper rational test at the first reversed Farey edge

If the question-mark function has an extra fixed point, some reduced fraction p/q in (5/12,3/7), with q > 2^5716233, satisfies

    q² |?(p/q) − p/q| < 509/4096 = 0.124267578125.

This lowers the previous strict bound of 1/8. Verifying the reverse inequality for all denominators above the cutoff would settle the five-fixed-point conjecture. That infinite arithmetic assertion remains open. [Rational witness and five-point implication](CertifiedRationalFanFloor.lean)

## The first reversal

Suppose every Farey vertex in the seed has normalized displacement at least c. Orient the rational anchor of the first reversal toward the edge. Let θ be its neighboring denominator divided by its own denominator, z its positive normalized displacement, and M its squared denominator divided by its birth-row dyadic scale. The neighboring vertex after k repeated subdivisions has signed normalized displacement

    E(k) = (θ+k)² (z + M/2ᵏ) − (θ+k).

On the other side replace θ by 1−θ and z by −z. At the first reversal time t, all E(k) for k<t are at least c, and E(t) is at most −c. Also ct<1. For c=509/4096 this leaves t=1,…,8. [Geometry and time bound](FirstFanThreshold.lean)

For each possible t, split on the signs at the opposite birth neighbor and the same-side neighbor after six subdivisions. On a closed rational interval containing θ the signed assumptions imply linear inequalities in z and M. Each of the 281 final intervals has three inequalities whose nonnegative weighted sum reads zero greater than or equal to a strictly positive rational. Lean checks both the weights and coverage of [0,1]. The largest subdivision depth is eleven. [Interval soundness](FanLinearCertificates.lean) · [Relaxed inequalities](RelaxedFanConstraints.lean) · [All certificates](CertifiedFirstFanTrees.lean)

## How much the fan constraints alone can prove

At c = 1017/8192 = 0.1241455078125 the normalized model is feasible. Take θ = 1693/2000, z = 1241459/10000000, M = 12304461/10000000 and t = 4. Lean verifies the signs up to the first reversal and the absolute floor at **every** neighbor on both sides. These real parameters describe the local model. Realizing them at an actual Farey birth would also require the denominator, dyadic scale and earlier rows to agree. The comparison confines the threshold attainable by the two infinite fan tests to an interval of width 1/8192. [All-level comparison model](NearSharpFirstFan.lean) · [Independent exact rational verifier](verify_first_fan_threshold.py)

