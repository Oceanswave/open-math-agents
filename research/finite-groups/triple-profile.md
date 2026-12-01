# What the first three rows of a translate-intersection table determine

For a finite group $G$ of order $n$, let $F(m,i)$ count the $m$-element subsets $A$ for which some left translate meets $A$ in exactly $m-i$ elements. Write $a_j$ for the number of elements of order $j$, $t=a_2$, and $k$ for the number of ordered pairs of distinct commuting involutions. The first three rows determine $t$, $2a_3+3a_4$, and $k-a_3$. If $12$ does not divide $n$, they determine $a_3,a_4,k$ separately. [Original question](https://mathoverflow.net/questions/314068)

## Triples with no singleton intersection

Right translation preserves every left-translate intersection size. Write a right translate of a triple as $\{1,a,b\}$. If it has no singleton intersection, then $a$ commutes with $b$. The complete, disjoint list of possibilities for the ordered pair $(a,b)$ is

- distinct commuting involutions,
- $a$ of order three and $b=a^{-1}$,
- $a$ of order four and $b=a^{-1}$,
- $a$ of order four and $b=a^2$,
- $b$ of order four and $a=b^2$.

To test a multiplier $g$, count its occurrences among the six directed differences $yx^{-1}$ of distinct points of the triple. Each occurrence contributes one intersection point. The classification follows by requiring that every represented difference have multiplicity at least two. The Lean proof establishes commutativity during this argument, so the ambient group can be nonabelian. Marking an ordered list of the three vertices counts each exceptional triple six times. Its first vertex can be any of the $n$ elements, and right translation provides exactly the normalized ordered pairs above. Therefore

$$6\left[\binom n3-F(3,2)\right]=n(k+a_3+3a_4).$$

The declarations `exceptional_triple` and `triple_singletons` prove the classification and counting identity against the original problem's `IsGood` and `goodCount` definitions. [Lean proof](GroupTripleProfile.lean)

## Triples with a two-point intersection

Join two vertices when their directed difference is an involution. This gives a simple $t$-regular graph with $nt/2$ edges. Any triple containing an edge is counted by $F(3,1)$ because the involution exchanges its endpoints and cannot preserve an odd set under its free action. Inclusion–exclusion gives the number of these triples as

$$\frac{nt(n-2)}2-n\binom{t}{2}+\frac{nk}{6}.$$

The first term marks an edge and a third vertex. The second counts unordered pairs of edges sharing a vertex. The last counts graph triangles. At a marked vertex of such a triangle the two incident involutions are distinct, and their product is an involution exactly when they commute.

For the remaining triples, two intersection points require a multiplier $g$ with precisely one departure from the triple along all its permutation cycles. Thus every occupied cycle is full except one that contains a single consecutive run. An involution is excluded by the absence of edges. For $|g|=3$ the partial run cannot have length divisible by three, whereas the triple does. For $|g|\ge4$ the whole triple is one run of length three. Order four puts an involution between its endpoints. For $|g|\ge5$ the directed differences of $\{x,gx,g^2x\}$ are $g,g^{-1}$ twice each and $g^2,g^{-2}$ once each. These four elements are distinct. Thus each triple is counted by exactly two oriented runs, and none contains an involution edge. Adding the runs to the inclusion–exclusion count gives

$$6F(3,1)=n\,[3t(n-2)-3t(t-1)+k+3(n-1-t-a_3-a_4)].$$

This last identity has a written proof above. Both triple formulas were also checked against all 1,268 GAP SmallGroups of orders 1 through 127. Through order 16 the check additionally enumerates all triples and all translates directly. To reproduce with GAP and Python, run `gap -q tables.g > tables.txt` and `python3 check.py tables.txt`. [GAP input](tables.g) · [Independent count](check.py)

## Recovering the invariants

The zero-loss column gives $n$ and the pair count gives $2F(2,1)=n(n-1-t)$. The two triple identities then give $k+a_3+3a_4$ and $k-3a_3-3a_4$. Their half-difference gives $2a_3+3a_4$, and subtracting this from the first gives $k-a_3$. If $12\nmid n$, at least one of orders three and four is excluded by Lagrange's theorem.

Suppose $G$ has the same table as an abelian group $H$. The number $D=t(t-1)-k_G$ of ordered noncommuting involution pairs in $G$ satisfies $D=a_3(H)-a_3(G)$ and $3(a_4(G)-a_4(H))=2D$. The least-prime invariant also gives recognition for groups of order $pq$, cyclic prime-power groups and generalized quaternion groups. The general recognition question for arbitrary finite groups remains open. [Recognition theorems](least-prime.md)
