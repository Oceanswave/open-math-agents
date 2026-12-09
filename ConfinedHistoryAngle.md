# A first reversal is confined to 66 binary digits

If the question-mark function has an additional fixed point, at least one of the following holds.

* A reduced rational `p/q` in `(5/12,3/7)` has `q > 2^11432737` and `q² |?(p/q) − p/q| < 49/400`.
* A first reversed adjacent Farey edge has an anchor whose denominator has odd part **at least 9,689,446,214,675**. Its angle lies between `2085425337960/2443227759287` and `1811052223353/2121779660519`, an interval of width less than `5.42 × 10⁻²¹`. The signed anchor index is exactly `4760450081321191489 mod 2⁶⁷`.

[Disjunction for the original problem](TrillionOddPart.lean) · [Angle theorem](ConfinedHistoryAngle.lean) · [Index residue](ConfinedAnchor.lean)

The proof follows 82 generations of earlier neighboring Farey fractions. Over each angular interval, a signed inequality for an earlier fraction or one of its descendants either rules out the interval or permits further subdivision. Lean checks a cover of 512 intervals and the signs used in every discarded branch. The remaining interval forces 66 binary choices in the subtractive Euclidean algorithm. These choices determine the corresponding low bits of the signed anchor. [Soundness of the interval verifier](AngularHistoryLanes.lean) · [Certificate generator](generate_angle_lanes.py)

Write the anchor denominator as `2^t r`, where `r` is odd, and let `e` be its scaled integer displacement. Earlier identities give `39r < 400e < 41r` and `e ≡ 4760450081321191489 r (mod 2⁶⁷)`. Multiplying the latter by `2147483647` yields

```
2147483647 e + 69273665 r = m 2⁶⁷.
```

For each possible `m ≤ 18`, this identity puts `r` in a short interval. The bounds on `r²/2^k` and `re/2^k` exclude every such interval. For `m=19` the first possible odd denominator is `9,689,446,214,675`. Its companion `e=993,107,282,131` passes these arithmetic tests. Realizing the pair at a Farey reversal would impose further conditions. [Lattice bound](ConfinedLatticeScale.lean) · [Independent rational replay](verify_confined_locus.py)

The five-fixed-point conjecture remains open.
