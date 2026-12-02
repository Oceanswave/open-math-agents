# A closed convex surface has no dense orbit of farthest points

Let $K$ be a compact convex body in three-dimensional Euclidean space with nonempty interior. Equip its boundary $S$ with intrinsic path distance $d$. Suppose a sequence $(x_n)$ is dense in $S$ and each $x_{n+1}$ maximizes $d(x_n,\cdot)$. Allow arbitrary choices among ties. This is the density question in [MathOverflow 508230](https://mathoverflow.net/questions/508230).

Write $r(x)=\max_{y\in S} d(x,y)$. The intrinsic distance induces the usual topology on $S$, and $r$ is continuous since the triangle inequality gives $|r(x)-r(y)|\le d(x,y)$. For the topology claim, translate an interior point to zero and choose radii $0<a<b$ with $aB\subset K\subset bB$, where $B$ is the closed unit ball. The Minkowski functional $p$ of $K$ satisfies $|p(u)-p(v)|\le |u-v|/a$ by subadditivity and $p(u)\ge 1/b$ on the unit sphere. Hence $u\mapsto u/p(u)$ is Lipschitz and maps the unit sphere bijectively onto $S$, with continuous inverse $x\mapsto x/|x|$. Images of shorter great-circle arcs give intrinsic distances tending to zero as their endpoints coalesce. Conversely, chord length is at most path length. This also gives compactness and absence of isolated points in the intrinsic metric.

Symmetry gives, for each $n$,

$$r(x_n)=d(x_n,x_{n+1})\le r(x_{n+1}).$$

Every tail of the orbit is dense, since deleting finitely many points from a dense set in this surface leaves a dense set. Fix $n$. The closed set $\{x:r(x)\ge r(x_n)\}$ contains the whole tail starting at $n$, so it contains $S$. Taking $x=x_0$ shows $r(x_n)=r(x_0)$ for every $n$. Density and continuity now make $r$ constant on $S$.

Theorem 3 of Vîlcu and Zamfirescu says that a closed convex surface of constant intrinsic radius has a single-valued, involutive farthest-point map $F$. It applies to arbitrary closed convex surfaces in three-dimensional Euclidean space, including nonsmooth boundaries. Therefore $x_{n+2}=F(F(x_n))=x_n$. The range has at most two points and cannot be dense on a surface homeomorphic to the sphere. This disproves the existence assertion. [Vîlcu and Zamfirescu, *Symmetry and the farthest point mapping on convex surfaces*](https://doi.org/10.1515/advgeom.2006.023)

The accompanying Lean file proves the dense-tail lemma, constancy of a continuous observable increasing along a dense orbit, and the two-point obstruction from uniqueness. The use of Theorem 3 above is a literature argument.
