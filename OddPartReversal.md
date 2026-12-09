# An obstruction on the odd part of a Farey denominator

Suppose Minkowski’s question-mark function has more than the five expected fixed points. One of the following statements holds.

* There is a reduced rational `p/q` in `(5/12,3/7)` with `q > 2^11432737` and `q² |?(p/q) − p/q| < 49/400`.
* At an age-four first reversal, write the central Farey vertex as `p/q` and factor `q = 2^t r` with `r` odd. Then `r ≥ 36133`.

The second statement excludes every dyadic multiple of every odd integer below 36,133 from serving as this central denominator. It applies for arbitrarily large exponents `t`.

For the proof, let `J` be the odd mesh index at depth `n`, and let the sign `s = ±1` give the orientation of the first reversal. The residual is `D = s(Jq − 2^n p)`. The mass bounds give `n = 2t + k` for a natural number `k`. Then `D = 2^t e`, where `e` is a positive integer coprime to `r` and `e ≡ sJr (mod 2^(t+k))`. The normalized mass and displacement become `r²/2^k` and `re/2^k`. In particular, `2^k ≤ r² < 2^(k+1)`, so `r` determines the scale.

The two possible angle intervals give `sJ ≡ 1089 (mod 16384)` or `sJ ≡ 2113 (mod 4096)`. For `r < 36133`, the bounds `39r < 400e < 41r` give `e < 4096`, so either congruence determines `e` exactly. The interval’s nine linear inequalities and coprimality then eliminate every possible odd `r` in this range. At `r = 18145` the linear inequalities alone admit `e = 1825`, but both are divisible by five. The first surviving arithmetic tuple has `r = 36133`, `e = 3685`, `k = 30`. Whether a mesh vertex can realize it is a separate question.

[Formal alternative](OddPartReversalObstruction.lean) · [Dyadic factorization](PrimitiveDyadicScale.lean) · [Kernel-checked finite sieve](PrimitiveResidualSieve.lean) · [Independent replay](verify_odd_part_reversals.py)
