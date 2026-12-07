# Lower bound for the squarefree parameter in MathOverflow 191889

Suppose positive coprime integers x < y give a smaller value of x⁴ + y⁴ than the Elkies–Goel example. Write x⁴ + y⁴ = b³k² with b squarefree. In the project's remaining case **b ≥ 1,520,417**, **k ≥ 28,673**, and **b ≤ 1,554,494,099**. [Exact hypotheses and classification](ConicFrontier28673x353601281.lean) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191889.R1.H3.R1.lean)

| Factors of b | Necessary conditions |
| --- | --- |
| One prime | b ≥ 353,601,281 and k ≤ 264,293. |
| Two primes a < d | a ≤ 39,427 and 20,480 ≤ d ≤ 175,000. |
| Three primes a < c < d | b ≥ 62,701,440, k ≤ 3,539,488, a ≤ 421, 1,920 ≤ c < 4,352, and d ≤ 47,625. Also ad < 1,520,417 ≤ cd. |

Lean checks every integer b from 10,001 through 150,000. The factor and residue constraints reduce the interval to prime and semiprime cases. Explicit ternary conic charts, bounded searches for squares, Gaussian quadratic residue tests, and the previous interval certificates exclude the surviving parameters. For a product of two primes the charts can account for different choices of sign in the two residue fields. This extends @masmt555's conic and height argument for the original range b ≤ 10,000. The earlier exclusion from 150,001 through 1,520,416 supplies the final lower bound. [Complete interval](BelowCensus150001.lean) · [Conic and quartic proof](WiderConicSearch.lean) · [Earlier exclusion](NoMiddleFrom150001.lean) · [Original contribution](https://github.com/lefttosolve2/open-math-agents/pull/138826)

## Verification

Use the [formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. After loading the mathlib cache, run `./verify.sh /absolute/path/to/formal-conjectures` in a fresh copy of this archive. The script checks the SHA-256 manifest, compiles all 10,695 Lean sources in dependency order, and audits the final theorem. Its only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`. The search scripts below reproduce candidate charts. The checked proofs contain the integer data and require only Lean for verification. [Prime charts](prime_conic_charts.py) · [Semiprime charts](mixed_conic_charts.py) · [Axiom report](axioms.txt)
