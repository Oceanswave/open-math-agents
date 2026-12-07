# A bound on the squarefree part in MathOverflow 191889

Write a candidate smaller than 3088257489493360278725196965477359217 as x⁴ + y⁴ = b³k², with x and y positive and coprime and b squarefree. Under the large-parameter hypotheses of the project's reduction, Lean proves the following restrictions simultaneously.

* k ≥ 22,529 and b ≤ 1,825,617,924.
* b ≤ 250,000 or b ≥ 1,520,417.
* b has at most three prime factors. When b is composite, every prime divisor is at most 250,000. A prime b is at most 250,000 or at least 110,331,649.
* For b ≥ 1,520,417 with exactly two prime factors, the larger factor lies between 12,288 and 250,000.
* If b = acd has three prime factors in increasing order, b ≥ 18,421,489, c ≥ 1,033 and 1,049 ≤ d ≤ 89,436.

The exact hypotheses and conclusion are in [CompositeFrontier110331649.lean](CompositeFrontier110331649.lean). The middle interval excludes prime and semiprime b by exhaustive rational-reconstruction checks. The prime-divisor interval uses a primitive short vector that represents all four quartic directions up to sign and interchange of the coordinates. For p ≥ 60,000,001, the size bound forces the complementary factor b/p below 41. Its admissible values are 1 and 17, so b ≡ 1 modulo 16 forces p ≡ 1 modulo 16. The upper part of the sieve checks this progression. [Residue proof](LargeDivisorResidue.lean)

Given the new upper bound on b, a divisor in the large prime interval has complementary factor below 17. Every prime factor of that complement must be 1 modulo 8, which forces the complement to be 1. For triples, the checked products of two primes and the checks for small middle primes exclude every middle factor below 1,033.

The interval below 1,520,417 also checks small complementary factors using a squarefree modulus and rules out the admissible triples. The semiprime lower bound checks both prime factors together. The remaining cases of the published Elkies–Goel minimum still require formal verification here.

The four-factor proof splits on the cube of the product of the three smallest prime factors. For a large cube, a short-vector test exhausts the primitive pairs. For a small cube, the remaining prime divides an explicitly screened quotient. The cofactor bounds use the project's Gaussian descent and a periodic sieve for squares. The largest-prime exclusion uses rational reconstruction modulo prime cubes. Individual Lean files retain the source credits. This continues the [project reduction for large squarefree parts](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-191889.R1.H3.R1.lean) and [the split by prime-factor count](https://github.com/lefttosolve2/open-math-agents/pull/220014).

## Verification

Use the [formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Load its mathlib cache, then run `./verify.sh /absolute/path/to/formal-conjectures` from this source directory. The script verifies the SHA-256 checksums, checks 6226 Lean modules in dependency order and prints the axiom audit. A fresh build can take several hours. An interrupted build resumes from completed modules.
