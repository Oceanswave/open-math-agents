# Which homogeneous elements vanish on a projective zero locus?

Let $R$ be a commutative ring graded by the natural numbers, $A$ a homogeneous ideal, and $B=R_+$ its irrelevant ideal. Write $V_+(A)$ for the homogeneous primes containing $A$ and missing some positive-degree element. Then

$$I(V_+(A))=(\sqrt A:B)=\{x\in R\mid xB\subseteq \sqrt A\}.$$

This holds for arbitrary homogeneous $A$, without a finite-generation hypothesis. For radical $A$, the elements gained modulo $A$ are exactly the elements of $R/A$ annihilating the image of $B$. Thus the equality in the question holds precisely when that annihilator is zero. [Original question](https://mathoverflow.net/questions/131170)

## Proof

The radical of a homogeneous ideal is the intersection of all homogeneous primes containing it. Suppose $x$ belongs to every such prime that misses $B$, and take $b\in B$. Every homogeneous prime above $A$ contains either $x$ or $B$, so all of them contain $xb$. Conversely, assume $xB\subseteq\sqrt A$ and take a homogeneous prime $P$ above $A$ with $b\in B\setminus P$. Then $xb\in P$, so $x\in P$. This argument works for any ideal $B$. For the irrelevant ideal, belonging to the intersection means each homogeneous component belongs to every relevant prime above $A$. These components generate the intersection, giving the formula for the vanishing ideal as defined in the question.

## A nonempty counterexample over the integers

In $\mathbb Z[X,Y]$, take $P=(2)$, $Q=(X,Y)$, and $A=P\cap Q$. Both ideals are homogeneous primes, so $A$ is radical. The prime $P$ is relevant because it misses $X$. Every relevant prime $J$ containing $A$ contains $P$. Indeed, choose $b\in Q\setminus J$. For every $x\in P$, the product $xb$ lies in $A\subseteq J$, which forces $x\in J$. Consequently $I(V_+(A))=P$. The constant $2$ belongs to $P$ and lies outside $Q$, proving strict containment. It also proves that no relevant prime over $A$ lies inside $Q$, answering the proposed intermediate assertion.

The [Lean proof](ProjectiveVanishing.lean) represents $P$ as the kernel of coefficient reduction modulo two and $Q$ as the kernel of projection to degree zero. It verifies the general formula, the removal of a component containing $B$, and both failures in the two-variable example.
