# Recognizing every finite cyclic group among arbitrary finite groups

**Theorem.** If a finite group $G$ has the same translate-intersection table as a cyclic group $C$, then $G$ is isomorphic to $C$. It suffices to know the common order, the one-loss entries $F(m,1)$, and the single entry $F(3,2)$. [Original problem](https://mathoverflow.net/questions/314068)

Write $a_j(G)$ for the number of elements of order $j$, and write $n=|G|=|C|$. The order is determined by $F(1,0)$. We recover the numbers $a_j$ by induction. The point requiring care for a possibly nonabelian $G$ is counting subsets for which several small-order multipliers can witness the same loss.

## The subgroup containing the short witnesses

Fix $m\ge2$ and suppose $a_d(G)=a_d(C)$ for all $d<m$. For each $d<m$ dividing $n$, the cyclic group has $\varphi(d)$ elements of order $d$. Distinct cyclic subgroups of order $d$ have disjoint sets of generators, each of size $\varphi(d)$. Thus $G$ has a unique cyclic subgroup of order $d$, and it is normal.

For each prime $p$ for which $p\mid n$ and $p<m$, take the largest power $p^e$ dividing $n$ with $p^e<m$, and take the unique cyclic subgroup of that order. The subgroups chosen for different primes commute elementwise. Indeed, their commutators lie in their intersection by normality, and their coprime orders make this intersection trivial. Their product $K$ is therefore cyclic, of order the product $D$ of the chosen prime powers. The empty product is the trivial subgroup.

Every element $g$ of order $d<m$ lies in $K$. By Lagrange, $d\mid n$, and by construction $d\mid D$. The cyclic group $K$ contains a cyclic subgroup of order $d$, which by uniqueness is precisely $\langle g\rangle$. The matching cyclic subgroup $L$ of order $D$ in $C$ likewise contains every element of $C$ of order less than $m$.

Let $S_m(G)$ count $m$-subsets $A$ admitting a witness of order less than $m$ with $|A\setminus gA|=1$. Choose an isomorphism $K\to L$ and a bijection between their right cosets, which have the same index. In each matched pair of cosets fix representatives $x,y$ and send $kx$ to the image of $k$ times $y$. This is a bijection of the ambient sets intertwining all translations by $K$ with the corresponding translations by $L$. It preserves the entire existence condition with all its witnesses simultaneously, so $S_m(G)=S_m(C)$.

## The first four orders

The identity is the only element of order one, and $2F(2,1)=n(n-1-a_2)$ gives agreement at order two. In particular both groups have at most one involution. The number of ordered pairs of distinct commuting involutions is zero in each, so $F(3,2)$ determines $a_3+3a_4$. [Exceptional-triple identity](triple-profile.md)

At $m=3$ the subgroup argument gives equality of $S_3$. The other contributors to $F(3,1)$ are three-term runs with step of order at least five, counted twice by their orientations. A step of order four also gives an involution witness, already counted by $S_3$. Steps of order three cannot have exactly one loss on three points. Hence
$$F(3,1)-S_3=\tfrac n2(n-1-a_2-a_3-a_4).$$
This determines $a_3+a_4$. Together the two sums determine both $a_3$ and $a_4$.

## The induction

Suppose $m\ge4$ and all orders through $m$ agree. The one-loss counting recurrence in the Lean reduction is valid in every finite group:
$$F(m,1)=S_m+\frac n2\sum_{d\ge m+2}a_d+
\mathbf{1}_{m+1\text{ prime}}\frac n m a_{m+1}.$$
For a step of order greater than $m$, the subset is a consecutive run. A run with step of order at least $m+2$ has two witnesses, the step and its inverse. If the step has order $m+1$, the subset is a coset with one point missing. For composite $m+1$ that coset also supplies a witness of order less than $m$. For prime $m+1$ its $m$ nonidentity elements are exactly its witnesses. A step of order $m$ cannot give one loss on $m$ points. The classification and all multiplicities are formalized in `counts_partition`, `long_count`, and `middle_count`. [Lean counting recurrence](https://github.com/Oceanswave/open-math-agents/blob/73b2e0f2e43761286b57d173b961276420ce05ba/reductions/mo-314068.R2.lean)

Replace the tail in the formula by $n-\sum_{d\le m}a_d-a_{m+1}$. All terms except $a_{m+1}$ now agree, since $S_m(G)=S_m(C)$. Its coefficient is $-n/2$ when $m+1$ is composite and $n(1/m-1/2)$ when $m+1$ is prime. Both are nonzero. This proves equality at the next order.

Finally $C$ has an element of order $n$, so $G$ does too, and that element generates $G$. This also covers the trivial group. The Lean declaration `GroupRecognitionProof.cyclic_recognition` proves the full theorem, including the subgroup construction, the simultaneous transport of short witnesses and the induction. The reduction uses this result before splitting the remaining noncyclic cases. [Kernel-checked cyclic recognition theorem](https://github.com/Oceanswave/open-math-agents/blob/dc1d387fbeb487d470b8b8aeef9cb95594bf05a2/reductions/mo-314068.R2.lean)
