# Binary digits and dyadic orbits of Minkowski’s question-mark function

Every fixed point strictly between 0 and 1/2 has the same first **2,000,005 binary digits**. The [digit file](binary-digits.txt) contains ASCII zeros and ones followed by a newline. Its SHA-256 is `57b92341fd441b5132865128c99422cf351c7bb55ad2d40626e2255491e48a08`. All 102 terms in the OEIS sequence record agree with the prefix. The [Lean theorem](FixedPointBinaryDigits.lean) gives the exact integer floor of 2²⁰⁰⁰⁰⁰⁵x, including the leading zero in its prescribed width. Every such fixed point is irrational, so the binary expansion is unambiguous. [OEIS A048820](https://oeis.org/A048820)

Let f be Minkowski’s question-mark function. Consider a reduced dyadic z = k / 2ᵐ in (5/12, 3/7). If m ≤ 2,000,005, some iterate of f moves z by more than 2⁻ᵐ. The theorem is [escape2000005](Orbit2000005.lean).

For any m > 2,000,005, suppose every iterate stays within 2⁻ᵐ of z. Every iterate then has the same prescribed first 2,000,005 binary digits. The exact integer specifying these digits and the statement are in [TwoMillionPrefix.lean](TwoMillionPrefix.lean). The unbounded case of the [orbit-escape reduction](https://github.com/lefttosolve2/open-math-agents/pull/222027) remains open.

The proof brackets a trapped orbit between two fixed points. A Stern–Brocot interval calculation places every such fixed point inside one binary cell. Exact integer matrices certify the successive subdivisions. The closed form for a matrix segment and the proof that two segments compose are in [MatrixSegments.lean](MatrixSegments.lean). The starting equations and proof credits are retained in the individual sources.

## Reproduce the checks

Use [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean `leanprover/lean4:v4.33.1` and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Once the mathlib cache is available, run `./verify.sh /absolute/path/to/formal-conjectures` from this directory. It verifies source checksums, builds 190 modules in dependency order, and audits all four theorems. A fresh check uses several gigabytes of memory and can take hours. The final axiom list for each theorem is `propext`, `Classical.choice`, and `Quot.sound`.
