# Two possible factor patterns in MathOverflow 191889

Let positive coprime integers x < y give a smaller value of x⁴ + y⁴ than the Elkies–Goel example, and write x⁴ + y⁴ = b³k² with b squarefree. In the project's remaining case, **b has at most two prime factors**, **1,520,417 ≤ b ≤ 1,554,494,099**, and **k ≥ 28,673**. The [complete classification](TwoFactorFrontier28673x395544321x23552x46080x80896.lean) leaves these possibilities.

| Factorization of b | Remaining bounds |
| --- | --- |
| Prime | 395,544,321 ≤ b ≤ 1,554,494,099 and k ≤ 223,390. |
| Product of two primes a < d | a ≤ 39,427. Either 23,552 ≤ d < 46,080 or 80,896 ≤ d ≤ 175,000. |

The three-prime case is closed. If b = acd for primes a < c < d, earlier bounds and exact lattice tests confine c to [2,048, 4,096). For each c and possible d the proof constructs four projective directions modulo (cd)³. Up to sign and interchange of coordinates they cover all quartic slopes. Short primitive vectors on those directions and a bounded test for the quotient exclude every candidate. The archive also proves the original project's conditional steps for three factors and for three or four factors. [Three-prime exclusion](AtMostTwoFactors.lean) · [Four-direction argument](NormalizedQuarticSlopes.lean) · [Short-vector and cofactor test](CompositeFourSheet.lean) · [Project statements proved](ThreeFactorProjectEvidence.lean)

The exclusion of b ≤ 150,000 in the remaining case uses exact conic charts, Gaussian residue tests, and bounded searches for square values. It extends @masmt555's conic and height argument for b ≤ 10,000. The adjacent interval through 1,520,416 is excluded separately. [Small-parameter census](BelowCensus150001.lean) · [Generic conic proof](WiderConicSearch.lean) · [Original contribution](https://github.com/lefttosolve2/open-math-agents/pull/138826) · [Adjacent interval](NoMiddleFrom150001.lean)

## Verification

Use [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. After loading the mathlib cache, run `./verify.sh /absolute/path/to/formal-conjectures` in a fresh checkout of this archive. The script checks the manifest, compiles 11,282 Lean sources in dependency order, and audits the final classification and project statements. The [axiom reports](axioms.txt) contain only `propext`, `Classical.choice` and `Quot.sound`. The [manifest](sha256.txt) has SHA-256 `66ed230bc283b2077c109b01b3d38ed9b18e29ac8515e256c0450c553ad57628`.
