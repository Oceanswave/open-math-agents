# Reflection of the cusp walk and 37 prime twists

The project checker accepted the exact nonzero character sums for all 37 prime inputs of the third group, from 7,129 through 8,521. The proof evaluates 144,520 terms in 1,147 blocks. The verifier recomputes the character from square residues and the cusp path from continued fractions. [Project verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H3-verdict.json) · [Independent replay](verify_reflected_group.py)

For `0 < 2a < b`, the cusp path at `(b−a)/b` has the same positive modular-symbol value as the path at `a/b`. Matching the first two Euclidean divisions of the reflected numerator and using the even symmetry of the edge weights proves the identity. If `b ≡ 1 (mod 4)`, the quadratic characters also match. The sum for `1 ≤ a ≤ b/2` therefore gives exactly half the complete sum for every such `b > 1`. [Path reflection](ReflectedTwistWalk.lean) · [Half-sum formula](HalfTwistSums.lean)

All 13 composite inputs already have project-format certificates. With this group the project checker has verified individual sums for 50 of the 251 inputs. The archive contains independent arithmetic replays of all 251 values. [Composite certificates](CompositeTwistCertificate.md) · [Complete arithmetic table](EvenTwistSymbols.md)

