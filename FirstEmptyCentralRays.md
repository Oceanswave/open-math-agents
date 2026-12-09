# Exact first empty cells beside a dyadic vertex

At depth `m`, write the dyadic coordinate as `z=j/M`, where `M=2^m`. Its Farey vertex is `p/q`, and the previous and next Farey vertices have denominators `b,d`. Set `D=Mp-jq`. In the row `m+k`, compare each dyadic cell touching `z` with its corresponding closed Farey interval.

| Side of `z` | Exact condition for nonempty intersection |
| --- | --- |
| Left | `D(b+kq)≤M` and `−D2^k≤q` |
| Right | `−D(d+kq)≤M` and `D2^k≤q` |

For `D>0`, the first empty left cell occurs at the least `k` with `|D|(b+kq)>M`. The first empty right cell occurs at the least `k` with `|D|2^k>q`. For `D<0` the sides exchange and the linear test uses `d`. [Signed inequalities](SignedRayLifetime.lean) and [explicit integer cutoffs](FirstEmptyCentralRays.lean).

If these first empty indices are `l,r`, every point of the closed interval from `z-2^{-(m+l)}` to `z+2^{-(m+r)}` is fixed-free. Both endpoints are included. [Fixed-free interval proof](CentralFixedFreeGap.lean).

| Candidate depth | Index | Signed displacement | Left stop | Right stop | Gap covers a candidate half |
| ---: | ---: | ---: | ---: | ---: | --- |
| 5 | 13 | −1 | 5 | 4 | No |
| 9 | 215 | −40 | 2 | 1 | Yes |
| 10 | 430 | −9 | 5 | 1 | Yes |
| 14 | 6887 | −151 | 3 | 1 | Yes |
| 16 | 27549 | 70 | 1 | 5 | Yes |

The remaining depth-five split clears at row ten. For arbitrary depth, the five-fixed-points conjecture is equivalent to eventually clearing a half for every candidate whose midpoint gap fails this test. [Precise equivalence](FixedFreeRowCompleteness.lean). The universal clearance remains open. [Independent finite row replay](verify_central_rays.py).

