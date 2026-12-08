# Testing the five-fixed-point conjecture by finite rational orbits

Let $f$ be Minkowski's question-mark function and $J=[5/12,3/7]$. Starting with the dyadic cell $[27549/65536,27550/65536]$, signed bisection picks a nested cell at each refinement. Write $a_n,b_n$ for its endpoints after $n$ refinements. The five-fixed-point statement is equivalent to the following integer problem.

> For every $d$, some $n\ge d$ and finite $k,h$ satisfy $f^k(a_n)<5/12$ and $f^h(b_n)>3/7$.

The endpoints are dyadic, and the function takes rational inputs to computable dyadic outputs. The iteration counts can differ. [Equivalence with the original statement](CanonicalEscapeCriterion.lean)

## Why escape detects uniqueness

Let $\ell,u$ be the least and greatest fixed points in $J$. An orbit starting at $x\in J$ stays in $J$ forever exactly when $\ell\le x\le u$. For $x<\ell$, the displacement $t-f(t)$ has a positive minimum on $[5/12,x]$. While the orbit remains there each iterate decreases by at least that amount. The upper side has the symmetric proof. Monotonicity traps the entire interval between the extrema. [Proof](TrappedSeedHull.lean)

Opposite exits put every fixed point in $J$ strictly between the endpoints. Arbitrarily fine brackets then force $\ell=u$. Conversely, if $\ell=u$, this fixed point is irrational and lies strictly between the two dyadic endpoints at every depth. Both endpoints therefore escape. For an individual rational input, the directed interval cover from the preceding reduction exists exactly when the orbit of its image exits $J$. [Individual rational inputs](IndividualOrbitTail.lean) [Criterion for all rational points](RationalSeedEscapes.lean)

## Finite certificates

A chain of dyadic bounds certifies an exit without expanding the exact denominators of successive forward iterates. To certify $f(x)\le y$, compute the Stern–Brocot vertex $s$ at dyadic ordinate $y$ and check $x\le s$ by cross multiplication. The reverse inequality gives a lower bound. The final bound in each chain lies outside $J$. [Soundness of the integer checker](DyadicOrbitLadders.lean)

Lean certifies that **every bracket through refinement 1,024** has left endpoint below $5/12$ after 30 iterations and right endpoint above $3/7$ after 31. This includes dyadic denominator exponents up to 1,040. At refinement 64 the corresponding bounds are 13 and 15 iterations. Each bound propagates to all shallower levels by monotonicity. [1,024-refinement certificate](OrbitExit1024.lean) [64-refinement certificate](OrbitExit64.lean)

Independent integer checks extend the finite calculation to refinement **16,384**, where 50 left and 52 right iterations suffice. The table gives sufficient iteration counts for explicit outward rounding. Reproduce it with the Python verifier. The unbounded-depth condition remains open. [Integer verifier](verify_orbit_ladders.py) [All computed depths and precisions](orbit-ladders-depths.tsv)

The project checker accepted the new reduction and both bridge proofs locally. The prerequisite was submitted in project PR 227405. The three new files and their checker reports are included in this archive while they await eligibility for the project queue. [Prerequisite submission](https://github.com/lefttosolve2/open-math-agents/pull/227405) [Project files and verdicts](seed-escape-project)

