# Extremal subcones under quotient by their span

Let $C$ be a convex cone over a linearly ordered field. A subcone $F$ is *extremal* if $x,y\in C$ and $x+y\in F$ imply $x,y\in F$. Suppose $0\in F$ and write $q$ for the quotient map by $W=\operatorname{span}F$. Proposition 2.6.5 gives salience of $q(C)$ over the reals. The Lean development also constructs an order isomorphism

$$\{G\mid G\text{ extremal in }C,\ F\subseteq G\}\ \cong\ \{H\mid H\text{ extremal in }q(C),\ 0\in H\}.$$

The maps are $G\mapsto q(G)$ and $H\mapsto C\cap q^{-1}(H)$. The order is inclusion. These statements apply in arbitrary dimension. [Datta, Schwede and Tucker, Section 2.6](https://arxiv.org/html/2402.16974v2#S2.SS6)

For the inverse formula, take $x\in C$ and $z\in G$ with $q(x)=q(z)$. Write $x-z=a-b$ with $a,b\in F$. Such a representation exists because the differences of elements of $F$ form its linear span. Then $x+b=z+a\in G$, so extremality gives $x\in G$. Thus the image of $G$ determines every member of $G$ inside $C$. Applying this argument to a sum also proves extremality of $q(G)$.

The correspondence preserves exposed subcones. If a supporting linear form cuts out $G$ and $F\subseteq G$, the form annihilates $W$, so it descends to the quotient. In the other direction, composing a supporting form with $q$ gives the required supporting form on $C$. Here the zero form is allowed, so the whole cone is included.

The file also gives a criterion for an arbitrary linear map $f$. Its image cone $f(C)$ is salient exactly when $x,y\in C$ and $f(x+y)=0$ imply $f(x)=0$. Indeed, a violation supplies opposite nonzero elements of the image, and every such pair lifts to a violation. [Checked Lean source](ExtremalQuotient.lean)
