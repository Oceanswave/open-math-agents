# Hausdorff dimension of the fixed points of Minkowski’s question-mark function

The fixed points of Minkowski’s question-mark function on [0, 1] form a set of Hausdorff dimension at most **49/50**. The theorem applies to every function satisfying the project’s defining equations. The conjectured cardinality is five. [Proof of the dimension bound](FullFixedPointDimension.lean)

On I = [24/55, 7/16], call a point z slow if arbitrarily close points t in I have secant slope (f(t) − f(z)) / (t − z) at most 1/3. Let f denote Minkowski’s question-mark function and g(z) = (4 + z) / (12 − 5z).

The ordinates f(z) of all slow points, and the abscissas z of all slow crossings f(z) = g(z), each form a set of Hausdorff dimension at most 49/50. The two statements are in [TwelveDimension.lean](TwelveDimension.lean). The result applies to every function satisfying the project’s characterization of the question-mark function. Whether any slow crossing exists in I remains open.

Slow secants force a small product of adjacent Stern–Brocot denominators at arbitrarily large depths. For each 12-bit word the proof computes an integer upper bound for 4096 divided by the cube root of its denominator growth factor. The 4096 weights sum to 877270. Their products bound the number of admissible prefixes, yielding a convergent Hausdorff covering sum at exponent 49/50. The inverse map of g is 32-Lipschitz on nonnegative ordinates, which transfers the bound to the crossing abscissas. This strengthens the measure-zero obstruction in [submission 222621](https://github.com/lefttosolve2/open-math-agents/pull/222621).

Crossings that are not slow are isolated because the secant slope of g is at most 1/3 throughout I. These crossings are countable. The result therefore covers all crossings and their ordinates. For a fixed point x below 1/2, the project’s localization supplies a crossing t with x = (13 + f(t)) / 32. This affine map and reflection about 1/2 preserve the upper bound. The remaining three points have dimension zero. [Countability and dimension of the crossings](AllCrossingsDimension.lean) · [Upstream localization proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a048820.R1.H2.lean)

## Verification

Use [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), Lean `leanprover/lean4:v4.33.1`, and mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Once its mathlib cache is available, run `./verify.sh /absolute/path/to/formal-conjectures`. The script verifies the source checksums, builds 34 modules in dependency order, and prints four axiom audits. Each reports `propext`, `Classical.choice`, and `Quot.sound`.
