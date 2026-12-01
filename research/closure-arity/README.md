# Closures of finite intersections

For $n\ge2$, a space has property $P_n$ if, for arbitrary open sets $U_1,\ldots,U_n$, every point in the closures of all the intersections with one $U_i$ omitted also lies in the closure of the full intersection. [MathOverflow question 490911](https://mathoverflow.net/questions/490911)

**Local criterion.** A space has $P_n$ exactly when no point is in the closures of $n$ pairwise disjoint open sets.

**Hausdorff examples.** For each $m\ge1$ there is a countable Hausdorff space with just one nonisolated point that satisfies $P_n$ exactly for $n>m$. James E Hanson answered the original question with compact Hausdorff examples obtained by gluing copies of the Stone–Čech compactification of the natural numbers along their remainder. The countable space below keeps a single free ultrafilter from that construction. [Hanson’s answer](https://mathoverflow.net/a/491755)

**Countable character.** A nonisolated Hausdorff point with a countable neighborhood base belongs to the closures of arbitrarily many pairwise disjoint open sets. Consequently a first-countable Hausdorff space satisfies any one of the properties $P_n$ exactly when it is discrete.

## The local criterion

Suppose the inclusion in $P_n$ fails at $x$. Choose an open neighborhood $W$ of $x$ disjoint from the full intersection. Set

$$
V_i=W\cap\bigcap_{j\ne i}U_j.
$$

Each $V_i$ accumulates at $x$, while every $V_i\cap V_j$ for distinct indices is empty. Conversely, given $n$ such disjoint open sets, let $U_i$ be the union of the $V_j$ with $j\ne i$. The full intersection is empty, and the intersection omitting $U_i$ contains $V_i$. This proves the equivalence point by point.

## The countable space

Take $m$ disjoint copies of the natural numbers and one additional point $z$. All points in the copies are isolated. Fix a free ultrafilter $\mathcal F$ on the natural numbers. A set containing $z$ is open if its trace on **each** copy belongs to $\mathcal F$. Singletons of isolated points are closed because $\mathcal F$ contains every cofinite set. This also separates them from $z$ by disjoint open neighborhoods. Every neighborhood of $z$ contains isolated points.

For any open set $U$, its closure contains $z$ precisely when the trace of $U$ belongs to $\mathcal F$ on **at least one** copy. A large trace meets the trace of every neighborhood. If all traces are small, the complement is an open neighborhood of $z$.

The $m$ copies themselves are disjoint open sets with $z$ in all their closures. Conversely, each open set accumulating at $z$ uses one of the $m$ copies as a witness. Two disjoint open sets cannot use the same copy because the intersection of two ultrafilter members is nonempty. This proves the exact threshold.

## Why the examples cannot be first-countable

Let $x$ be nonisolated in a Hausdorff space, and take a decreasing countable local base $B_k$ at $x$. Start with the whole space as a neighborhood $W_0$. At stage $k$, take another point in $W_k\cap B_k$ and separate it from $x$ by disjoint open sets. Intersect the neighborhood of the other point with $W_k\cap B_k$ to obtain a nonempty open patch $V_k$. Intersect the neighborhood of $x$ with $W_k$ to obtain $W_{k+1}$. The patches are disjoint and $V_k\subseteq B_k$. Grouping their indices by residues modulo $n$ produces $n$ disjoint open unions. Every neighborhood of $x$ meets each union arbitrarily far down the base. The local criterion now applies.

[ClosureArity.lean](ClosureArity.lean) verifies the criterion, the Hausdorff construction and its countability, its exact hierarchy, and the countable-character obstruction. All three main theorem audits list only the standard Lean axioms.
