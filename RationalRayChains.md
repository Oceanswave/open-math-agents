# Rational certificates for fixed-free intervals

Every closed segment inside `(0,1)` contains no fixed point of Minkowski’s question mark function if and only if a finite list of dyadic vertices certifies it. For each listed vertex, the checker computes the first empty adjacent cell on either side and the resulting closed interval. It accepts when successive intervals cover the segment, including their endpoints. [Certificate and proof of completeness](RationalRayChains.lean).

For a nonfixed point, continuity supplies a neighborhood where the displacement has a positive lower bound. A sufficiently small dyadic cell around that point has no overlap with its Farey cell. At its left endpoint the right-hand cutoff is zero, placing the point inside an open ray interval. These open intervals cover the whole complement of the fixed set in `(0,1)`. Compactness gives a finite cover of a closed segment. After using one interval, the proof discards it and continues from its right endpoint. [Open-cover proof](CompleteRayGapCover.lean).

The depth-five candidate requires exclusion of fixed points between `27/64` and `3/7`. These three closed gaps cover that interval.

| Dyadic center | Left endpoint | Right endpoint |
| --- | --- | --- |
| 27/64 | 863/2048 | 433/1024 |
| 217/512 | 433/1024 | 109/256 |
| 55/128 | 109/256 | 7/16 |

The other four recorded candidate halves each have a single-gap certificate. The conjecture that the function has exactly five fixed points is equivalent to the existence of a finite rational chain covering one half of every split candidate at every depth. That universal assertion remains open. [Five checked certificates and exact equivalence](CertifiedRayChainSplits.lean).

A standalone project reduction and proof certify that a segment contained in one closed gap has an empty clipped row after any requested starting depth. [Source](RayCoveredCode.lean), [project-format verdicts](project-extremal-separation), and [independent certificate replay](verify_rational_ray_chains.py).

