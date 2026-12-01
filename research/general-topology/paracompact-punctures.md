# A local sufficient condition for Banakh’s problem

Let κ be infinite. Suppose X is a Tychonoff space of weight κ with a set S of 2^κ points. Assume that for each z in S there is an open neighborhood U of z such that U minus {z} is paracompact. Then the disjoint sum Y of X and the real line has weight κ, and the space of separately continuous functions Y × Y → Y, with the pointwise topology, has a discrete subspace of size 2^κ. [Original question](https://mathoverflow.net/questions/186652/large-discrete-subspaces-in-spaces-of-separately-continuous-functions)

## A kernel on the neighborhood

Fix z and work first on U. For every point of U minus {z}, use Hausdorff separation to choose an open neighborhood disjoint from an open neighborhood of z. On the punctured space take a locally finite, subordinate covering by continuous real-valued bump functions. The functions take values between zero and one, and at each point at least one equals one. Extend each bump by zero at z. Each extension is continuous because its support misses a neighborhood of z.

For x and y in U put

\[
k(x,y)=\sum_i b_i(x)b_i(y).
\]

In a fixed row or column only finitely many summands can occur. Thus the kernel is separately continuous. Its diagonal is zero at z and at least one everywhere else.

## Extending the kernel to X

Complete regularity supplies a continuous t from X to [0,1] that is zero at z and one outside U. Put w(x) = max(1 − 2t(x), 0). On U × U put C(x,y) = w(x)w(y)k(x,y) and extend C by zero elsewhere. Every point outside U has a neighborhood on which w vanishes, which proves continuity across the boundary in each fixed row and column. Now set

\[
K_z(x,y)=2\big(C(x,y)+(1-w(x))(1-w(y))\big).
\]

We still have K_z(z,z) = 0. At every other point of U the diagonal is at least 2(w² + (1−w)²) ≥ 1. It equals two outside U.

## Discreteness and weight

Retract Y onto X using the identity on X and the constant z on the real summand. Compose this retraction in each input of K_z, and place the output in the real summand. The resulting map is separately continuous. Evaluating at (z,z) and requiring a real value below one picks out exactly the map indexed by z. These open sets exhibit a discrete family indexed by S.

A basis for X together with a countable real basis gives a basis for Y of size at most κ. Conversely every basis for Y restricts to a basis for X, so Y has weight exactly κ. The existence of qualifying spaces for every infinite cardinal remains open. [Lean proof](../formal-conjectures/BanakhParacompact.lean)
