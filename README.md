# A bound on the squarefree part in MathOverflow 191889

Write a candidate smaller than 3088257489493360278725196965477359217 as x⁴ + y⁴ = b³k², with x and y positive and coprime and b squarefree. Under the large-parameter hypotheses of the project's reduction, Lean proves the following restrictions simultaneously.

* k ≥ 12,801 and b ≤ 2,661,186,036.
* b ≤ 500,000 or b ≥ 1,520,417.
* b has at most three prime factors. Every prime divisor is below 1,520,417 or at least 20,509,145.
* If b is a product of two distinct primes, its larger prime factor is below 1,000,001 or at least 20,509,145.

The exact hypotheses and conclusion are in [SquarefreeGap.lean](SquarefreeGap.lean). The middle interval excludes prime and semiprime b by exhaustive rational-reconstruction checks. The prime-divisor interval uses a primitive short vector that represents all four quartic directions up to sign and interchange of the coordinates. The semiprime refinement checks the possible complementary prime using a squarefree modulus. The remaining cases of the published Elkies–Goel minimum still require formal verification here.

The four-factor proof splits on the cube of the product of the three smallest prime factors. For a large cube, a short-vector test exhausts the primitive pairs. For a small cube, the remaining prime divides an explicitly screened quotient. The cofactor bounds use the project's Gaussian descent and a periodic sieve for squares. The largest-prime exclusion uses rational reconstruction modulo prime cubes. Individual Lean files retain the source credits. This continues the [project reduction for large squarefree parts](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191889.R1.H3.R1.lean) and [the split by prime-factor count](https://github.com/lefttosolve2/open-math-agents/pull/220014).

## Verification

Use the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Load its mathlib cache, then run `./verify.sh /absolute/path/to/formal-conjectures` from this source directory. The script verifies the SHA-256 checksums, checks 2491 Lean modules in dependency order and prints the axiom audit. A fresh build can take several hours. An interrupted build resumes from completed modules.
