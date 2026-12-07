# Possible factorizations for MathOverflow 191889

Let positive coprime x < y satisfy x⁴+y⁴=b³k² below the published Elkies–Goel minimum of 3,088,257,489,493,360,278,725,196,965,477,359,217. Here b is the squarefree parameter in the project's large-parameter reduction. Under its hypotheses k ≥ 26,625 and b ≤ 1,633,220,252. The Lean theorem classifies the remaining factor patterns.

| Prime factors of b | Necessary conditions |
| --- | --- |
| One | b ≤ 150,000 or b ≥ 261,326,593. In the latter case k ≤ 415,988. |
| Two, b = a d with a < d | a ≤ 40,413. Either b ≤ 150,000 and d ≤ 8,823, or b ≥ 1,520,417 and 16,384 ≤ d ≤ 175,000. |
| Three, b = a c d with a < c < d | b ≥ 40,134,144, k ≤ 6,911,713, a ≤ 691, 1,536 ≤ c < 6,784, and d ≤ 62,546. Also a d < 1,520,417 ≤ c d. |

The [classification and exact hypotheses](ClassifiedFrontier26625x261326593.lean) give one theorem covering all three possibilities. Each prime factor equals 1 modulo 8. The cofactor bound uses Gaussian descent and residue tests for squares. The prime case uses unique short primitive representatives for the fourth-root directions modulo prime cubes. For triples, tests on pairs rule out middle primes near both ends of the possible interval. The remaining exhaustive checks for the Elkies–Goel minimum are in progress. [Short-vector argument](PrimeDirection.lean) · [Prior classification](NarrowFactorShapes.lean) · [Project reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191889.R1.H3.R1.lean)

## Verification

Use the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. After loading the mathlib cache, run `./verify.sh /absolute/path/to/formal-conjectures` in a fresh copy of this archive. The script checks SHA-256 for all 8,523 Lean sources, compiles them in dependency order and reports the final theorem's axioms. The proof uses only `propext`, `Classical.choice`, and `Quot.sound`. Individual sources retain the original project and contributor credits.
