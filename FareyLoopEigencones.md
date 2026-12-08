# Which matrices govern a fixed point’s return words?

At a Farey step, write the adjacent slopes as $a/m$ and $b/n$, with $an-bm=1$, and put $k=a+b$, $L=m+n$. Assume $m\ge2$ and $0<k<L$. For a binary tail whose factors shorter than $L$ satisfy the zero-count condition, Lean identifies two fixed matrices $U,D$ that act at its return positions. Their individual traces are those of the two parent Christoffel words. **Both orders of the mixed product have exactly the trace of the mediant Christoffel word.** [Return matrices and traces](FareyLoopTraceIdentities.lean)

The upper return starts at residue $k$, the lower at residue $k-1$. After $m$ rotation steps the first residue becomes the second. After $n$ steps the second becomes the first. Concatenating unlike returns therefore makes a complete cyclic period. On each parent loop, comparing the integer cumulative digit counts identifies a rotation of its parent word. Cyclic rotation preserves trace. [Rotated profiles](RotatedReturnProfiles.lean) · [Digit-to-matrix proof](ReturnWordTraceBridge.lean)

## The forward ray at every return

Suppose $x$ is a nondyadic fixed point of Minkowski’s question-mark function and its binary tail satisfies the same short-factor count condition. When both parent traces are at least 4, the projective parameter of $x$ at **every return boundary** lies between the positive eigenrays of $U$ and $D$. The theorem constructs a boundary less than $L$ digits after any prescribed delay and covers every subsequent return. [Fixed-point theorem](FixedReturnEigencones.lean)

For either return, its increasing projective map sends the next parameter toward its own positive eigenray by a contraction factor at most $1/2$. The parameters at all returns are bounded above by a finite constant determined by the two matrices. Looking arbitrarily far forward gives zero distance from the interval of the two eigenrays. [Invariant interval proof](TiledReturnEigencones.lean)

An independent integer calculation checks the parent and mixed trace identities for 1,492 Farey pairs. It also compares 86,784 periodic eigenrays exactly by eliminating the quadratic term from their defining equations. [Reproduction script](verify_farey_loop_traces.py)

These results establish the forward-ray and trace hypotheses in the fixed-contact argument. The comparison for the actual past row and the propagation of admissible digit counts across Farey steps are still needed for the full argument. [Earlier cutoff theorem](MixedReturnCutoff.md)

