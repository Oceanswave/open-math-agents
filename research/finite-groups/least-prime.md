# Recognizing finite groups of order pq and cyclic prime-power groups

The translate-intersection table recognizes every group of order $pq$ for distinct primes $p,q$. It also recognizes every cyclic group of prime-power order and every generalized quaternion group among all finite groups. These conclusions follow from a numerical invariant of the table and the classical group classifications below. [Original problem](https://mathoverflow.net/questions/314068)

## An element count from one table entry

Let $n>1$ be the group order, $p$ its least prime divisor, and $a$ the number of elements of order $p$. Write $F(m,i)$ for the number of $m$-subsets meeting some left translate in $m-i$ elements. The table gives $n=F(1,0)$. Each of the following formulas recovers $a$.

| Least prime | Entry | Formula |
| --- | --- | --- |
| $p=2$ | $F(2,1)$ | $2F(2,1)=n(n-1-a)$ |
| $p=3$ | $F(3,2)$ | $6[\binom n3-F(3,2)]=na$ |
| $p\ge5$ | $F(p-1,1)$ | $2(p-1)F(p-1,1)=n[(p-1)(n-1)-(p-3)a]$ |

In the first row, the exceptional pairs are exactly those exchanged by an involution. In the second, the order is odd, so there are no involutions or elements of order four. The triple classification gives the identity directly. [Triple classification](triple-profile.md)

For $p\ge5$, set $m=p-1$. A translate losing exactly one point has one partial run in the cycles of its multiplier $g$. Every nonidentity multiplier has order at least $p$, so the $m$ points form one consecutive run. If $g$ has order $p$ the run is a coset of its cyclic subgroup with one point removed, and each of the $p-1$ nonidentity elements of that subgroup is a witness. The subset lies in a unique such coset, since two distinct cosets of subgroups of order $p$ intersect in at most one point. Thus these subsets contribute $na/(p-1)$.

If $|g|\ge m+2$, the run has exactly two witnesses, $g$ and $g^{-1}$. Indeed any witness is a directed difference of two run points and hence a power of $g$. The translate by a shift of $s$ positions on a cycle of length $d$ loses $\min(s,d-s,m,d-m)$ points for $0<s<d$. Here $m,d-m\ge2$, so loss one requires $s=1$ or $s=d-1$. These subsets contribute $n(n-1-a)/2$. Adding the two contributions proves the last row. For example $F(4,1)=1430$ for the cyclic group of order $55$, and $F(4,1)=880$ for the nonabelian group of order $55$.

A further induction recognizes cyclic groups of arbitrary finite order. [Cyclic recognition proof](cyclic-recognition.md)

## Consequences for recognition

**Groups of order $pq$.** Suppose $p<q$ are primes. Up to isomorphism there is one cyclic group and at most one nonabelian group of order $pq$. The cyclic group has $p-1$ elements of order $p$. In the nonabelian case the Sylow $q$-subgroup is normal and the Sylow $p$-subgroup is not, since two normal Sylow subgroups would commute. The number of Sylow $p$-subgroups must then be $q$, so there are $q(p-1)$ elements of order $p$. The recovered count distinguishes the two groups whenever both exist. [Keith Conrad, *Semidirect Products*, Section 3](https://kconrad.math.uconn.edu/blurbs/grouptheory/semidirect-product.pdf#page=10)

**Cyclic prime-power groups.** A cyclic group of order $p^e$ has exactly $p-1$ elements of order $p$. A group with the same table thus has a unique subgroup of order $p$. The finite $p$-groups with that property are cyclic or generalized quaternion, the latter only at $p=2$. At a fixed order $2^e$ with $e\ge3$, both groups have one involution, so the number of ordered distinct commuting involution pairs is zero. Both also have no elements of order three. The singleton-intersection triple formula therefore determines their number of elements of order four. The cyclic group has two. In the generalized quaternion group the $2^{e-1}$ elements outside its distinguished cyclic subgroup all have order four, and the cyclic subgroup itself contains two more. This distinguishes the two groups and recognizes the generalized quaternion group as well. [Keith Conrad, *Generalized Quaternions*, Theorems 4.2 and 4.10](https://kconrad.math.uconn.edu/blurbs/grouptheory/genquat.pdf#page=8)

The numerical invariant is formalized as `GroupRecognitionProof.least_prime_count`. The exact large-prime identity is `GroupRecognitionProof.least_prime_entry`. Its proof uses the two-point and singleton-intersection entries at the small primes and the one-loss counting recurrence at larger primes. The family classifications in this section are deductions using the cited classical theorems. [Lean reduction](https://github.com/Oceanswave/open-math-agents/blob/73b2e0f2e43761286b57d173b961276420ce05ba/reductions/mo-314068.R2.lean)
