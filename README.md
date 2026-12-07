# Rational approximations to the fixed points of Minkowski’s question-mark function

For any H ≥ 1, at most **2344 H^(3/2)** reduced fractions x = p/q in [0,1] with q ≤ H satisfy **|?(x) − x| ≤ 1/q²**. This bounds the number of candidates at every height. The conjecture that there are exactly five fixed points remains open. [Counting theorem](GlobalRationalSparsity.lean)

At scale Q = 16ᵏ with Q ≤ q ≤ 16Q, the sharper estimate is 2307 · 64ᵏ. At mesh depth 8k, every candidate meets a Stern–Brocot rectangle crossed by one of three lines, y = x or y = x ± 256⁻ᵏ. For each line, at most 64 out of each 256 child rectangles meet it. Each surviving ordinate interval enlarged by 256⁻ᵏ holds at most 769 reduced fractions with q ≤ 16Q, by the spacing between two distinct reduced fractions. Applying the same argument to q ≤ 2Q gives at most 39 · 64ᵏ. [Translated lines](ShiftedRectangles.lean) · [Three-line covering](ShiftedNearDiagonal.lean) · [Shell bound](SparseRationalApproximation.lean)

An independent integer implementation checked 717,291 fractions with denominator at most 1,536. Exactly 13 meet the inverse-square displacement bound in that range. The script also checks ten scales up to depth 1,024. [Independent verifier](verify_sparse_cells.py) · [Exact results](sparse-cells-independent.json)

The archive includes a separate quantitative estimate for the distance of a fixed point to a reduced nondyadic p/q. For q < 2ᵉ, after 2t blocks of e bits the smaller Farey denominator is at least (e+2)ᵗ. Once (e+2)ᵗ > q and 6et ≥ 10e+3, the distance is at least 1/(q·2^(2et)). [Proof](VariableShadowDepth.lean)

## Hausdorff dimension

The Hausdorff dimension of the **entire** fixed-point set of Minkowski’s question-mark function on [0,1] is at most **3/4**. In any dyadic ordinate interval, at most **64 of its 256 equal subintervals** can contain a fixed point. Iterating that bound gives the dimension estimate. The exact number of fixed points remains open. [Dimension theorem](ThreeQuarters.lean) · [From parameter faces to the covering bound](WindowFaces.lean)

The proof writes each subinterval intersection as integer inequalities on the four coefficients of a fractional linear function. Scaling the coefficients reduces the search to six faces. A binary subdivision of those faces has 149,594 nodes and 74,800 leaves. Lean checks that each leaf meets at most 64 interval tests. An independent integer implementation replays the same subdivision. [Lean checker](BoxTreeChecker.lean) · [Independent checker](verify_dimension_tree.py) · [Subdivision data](box-tree-8-64.json)

## Earlier bounds

The fixed points of Minkowski’s question-mark function on [0, 1] form a set of Hausdorff dimension at most **log(42)/log(64)**, which is strictly below 9/10. The theorem applies to every function satisfying the project’s defining equations. The conjectured cardinality is five. [Proof of the dimension bound](AllOctaves.lean)

In every dyadic interval, at most 42 of its 64 equal open subintervals contain a fixed point. Thus at least 22 have empty interiors relative to the fixed-point set. After m rounds of subdivision there are at most 42ᵐ surviving intervals of width 64⁻ᵐ times the starting width. Dyadic endpoints form a countable set. This proves the bound on Hausdorff dimension. [Subdivision and covering](ProjectiveTree.lean) · [Hausdorff measure argument](ProjectiveHausdorff.lean)

The local Stern–Brocot description places all occupied subintervals of one parent on the graph of a common fractional linear function. It preserves the cross-ratio of any four points. Some quartets of the 64 rectangles have disjoint cross-ratio ranges in their two coordinates. The proof partitions the 64 positions into four groups and checks that at most 12, 10, 9 and 11 positions, respectively, can be simultaneously occupied. [Common transformation](ProjectiveRestriction.lean) · [Exact rational test](ForbiddenQuartets.lean) · [Counting argument](ProjectiveCapacity.lean)

On I = [24/55, 7/16], call a point z slow if arbitrarily close points t in I have secant slope (f(t) − f(z)) / (t − z) at most 1/3. Let f denote Minkowski’s question-mark function and g(z) = (4 + z) / (12 − 5z).

The ordinates f(z) of all slow points, and the abscissas z of all slow crossings f(z) = g(z), each form a set of Hausdorff dimension at most 49/50. The two statements are in [TwelveDimension.lean](TwelveDimension.lean). The result applies to every function satisfying the project’s characterization of the question-mark function. Whether any slow crossing exists in I remains open.

Slow secants force a small product of adjacent Stern–Brocot denominators at arbitrarily large depths. For each 12-bit word the proof computes an integer upper bound for 4096 divided by the cube root of its denominator growth factor. The 4096 weights sum to 877270. Their products bound the number of admissible prefixes, yielding a convergent Hausdorff covering sum at exponent 49/50. The inverse map of g is 32-Lipschitz on nonnegative ordinates, which transfers the bound to the crossing abscissas. This strengthens the measure-zero obstruction in [submission 222621](https://github.com/lefttosolve2/open-math-agents/pull/222621).

Crossings that are not slow are isolated because the secant slope of g is at most 1/3 throughout I. These crossings are countable. The result therefore covers all crossings and their ordinates. For a fixed point x below 1/2, the project’s localization supplies a crossing t with x = (13 + f(t)) / 32. This affine map and reflection about 1/2 preserve the upper bound. The remaining three points have dimension zero. [Countability and dimension of the crossings](AllCrossingsDimension.lean) · [Upstream localization proof](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a048820.R1.H2.lean)

## Verification

Use [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Fetch the mathlib cache and run `./verify.sh /absolute/path/to/formal-conjectures` from a fresh copy of this repository. It checks the manifest, both independent computations, 660 Lean sources, and the [axiom audits](axioms.txt). The SHA-256 of the manifest is `d07bd3eb1cb856833306fd4e58b87f55a6080bddc77ae17bd08d6e666760fbd7`.
