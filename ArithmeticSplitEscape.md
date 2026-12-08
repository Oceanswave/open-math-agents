# Testing a separating orbit with integers

If Minkowski’s question-mark function has two extreme fixed points in the seed interval, their coarsest separating binary midpoint must stay in one interval under every forward iterate. The interval is the intersection of the closed seed, its binary parent and the corresponding Farey parent. The preceding [separator theorem](AlignedSplitOrbit.md) identifies that interval.

Write the Farey endpoints as $a/b<c/d$ with $bc-ad=1$. Let the binary parent be $[i/M,(i+1)/M]$, where $M=2^n$. For a state $p/q$ in the Farey parent with $q>0$, set

$$u=cq-dp,\qquad v=bp-aq.$$

These coordinates are nonnegative, satisfy $au+cv=p$ and $bu+dv=q$, and have $\gcd(u,v)=\gcd(p,q)$. Thus $\min(b,d)(u+v)\le q$. If the usual rational question-mark algorithm gives $?(v/(u+v))=h/2^e$, then the exact next state is

$$?(p/q)=\frac{i2^e+h}{M2^e}.$$

This follows from the action of the Farey parent on rational coordinates and the affine action of the binary parent on their images. The formula includes both endpoints. The Euclidean evaluator has $e\le u+v$. Starting with $p=2i+1$ and $q=2M$, an integer test of the three interval inequalities followed by this update accepts through step $k$ exactly when all iterates from zero through $k$ lie in the intersection. [Local update](LocalSplitOrbit.lean) · [Finite and eventual escape equivalences](ArithmeticSplitEscape.lean) · [Coordinate bounds](LocalSplitHeights.lean)

There is also a cheap necessary condition on the first update. If the midpoint is a split candidate and its first image stays inside, then every nonnegative integer $k$ with $2^{n+1+k}\le bd$ satisfies $k|u-v|<\min(u,v)$ at the initial state. Indeed, the step is strictly smaller than the width $1/(bd)$ because its starting point is in the open Farey parent. The exact small-step criterion then gives the stated inequality. [Proof](SplitWeightBudget.lean)

An independent replay compares 12,264 local updates against direct Stern–Brocot evaluation. The five previously identified candidates through depth 8,192 escape at steps 2, 1, 1, 1 and 1, in increasing depth. Establishing eventual escape for every candidate remains open. [Replay](verify_arithmetic_split.py) · [Lean axiom audit](ArithmeticSplitAudit.lean)

