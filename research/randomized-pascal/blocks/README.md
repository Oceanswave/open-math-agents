# Finite residue patterns in the randomized Pascal triangle

Let each interior entry independently use addition with probability $p$ and absolute difference with probability $1-p$, with $0<p<1$. Write $A_{n,j}$ for the entry in row $n$, column $j$, numbering from zero. In almost every realization, the limiting frequency of each horizontal word on $m$ specified distinct offsets is $2^{-m}$ if every prescribed residue modulo four is even, and zero if any prescribed residue is odd. For example, each of the four ordered neighboring pairs $(0,0),(0,2),(2,0),(2,2)$ occupies one quarter of the triangular prefix in the limit. The statement holds simultaneously for all finite horizontal patterns. The original question asks about divergence of the mean value of the entries. The result here gives an almost-sure lower limit of at least one for that mean. [Original question](https://mathoverflow.net/questions/479618)

For a finite offset set $T\subset\mathbb N$ and prescribed even residues $v$, let $X_{n,j}$ indicate that $A_{n,j+d}\equiv v(d)\pmod 4$ for all $d\in T$. Set entries outside a row to zero. Count all starts with $0\le j\le n<N$, let $D_N=N(N+1)/2$, and write $F_N=D_N^{-1}\sum X_{n,j}$. Restricting the count to words entirely inside their row changes the frequency by at most $N\max(T)/D_N$ for nonempty $T$.

## The estimate checked in Lean

Put $q=|1-2p|$, $z=\max(3,2(1+q))<4$, $m=|T|$, and choose $w$ with $T\subseteq[0,w]$. For all nonnegative integers $k,s$, the sum of the sitewise probability errors through the first $2^k$ rows satisfies

$$
\sum_{n<2^k}\sum_{j=0}^{n}\left|\mathbb E X_{n,j}-2^{-m}\right|
\le 2^m\left[(2^s+w+1)(k+1)z^k+\frac{w}{2^s}4^k\right]+m3^k.
$$

The Lean development proves this estimate, convergence to zero of the normalized sum of absolute errors, and convergence of the expected frequency. The dependence on $w$ permits testing patterns whose offsets are widely separated. [Lean proof](PascalPatterns.lean)

To see where the estimate comes from, encode the second binary digit of an entry by its sign, positive for residues zero and one and negative for two and three. The parity of every entry is deterministic, given by the corresponding binomial coefficient modulo two. Below a run of odd entries, the next row supplies independent sign flips conditional on the parent row. As long as the descendants have even parents, their signs multiply. For a nonempty set of tested offsets $S\subseteq T$ at depth $r$ in this region, the exponent on seed $i$ in the resulting sign product is

$$
e_i=\sum_{d\in S,\,d\le i}\binom{r}{i-d}.
$$

Its conditional absolute mean is at most $q$ raised to the number of odd exponents. Write $r=b2^s+a$, $0\le a<2^s$, and $d_0=\min S$. Whenever $a+w<2^s$, the exponent at $i=t2^s+d_0$ has parity $\binom bt\bmod 2$. The term for $d_0$ has that parity by Lucas's theorem. For each $d>d_0$ with $i\ge d$, the low part of $i-d$ is $2^s-(d-d_0)>a$, which gives an even coefficient. This supplies at least as many odd exponents as there are odd coefficients in row $b$. At most $w$ choices of $a$ in each block fail the inequality. Summing over depths and dividing each dyadic triangle into three half-sized triangles and its central inverted region bounds every nonempty sign product. Expanding the word indicator in these products and counting the $3^k$ odd sites in the first $2^k$ rows gives the displayed bound.

## From the estimate to almost-sure frequencies

The following probability argument derives the single-realization statement from the checked estimate. Its scope includes arbitrarily small fixed positive biases.

1. **Normalize at arbitrary prefix lengths.** Let $2^{k-1}<N\le 2^k$ for $k\ge1$. The absolute errors are nonnegative and $D_N\ge 4^k/8$. Set $\lambda=z/4$, choose $\alpha>0$ with $2^\alpha\lambda<1$, and take $s=\lfloor\alpha k\rfloor$. For any fixed maximum number $M$ of offsets there is a constant $C_{p,M}$ such that, whenever $|T|\le M$, the normalized sum of absolute errors is at most
   $$
   C_{p,M}(w+1)(k+1)\rho^k,\qquad
   \rho=\max(2^\alpha\lambda,2^{-\alpha},3/4)<1.
   $$
   This holds for every prescription and absolute offset bound $w$, including translated patterns.

2. **Average neighboring starts.** Fix a word with $m\ge1$, $T\subseteq[0,r]$, and set $u=2^{-m}$. Replace each $X_{n,j}$ in $F_N$ by $H^{-1}\sum_{d=0}^{H-1}X_{n,j+d}$, producing $G_N$. In a given row, shifting a sum by $d$ changes its value by at most $2d$, including for short rows. Thus $|G_N-F_N|\le 2NH/D_N$. Jensen's inequality bounds $\mathbb E(G_N-u)^2$ by the average over starts of the expected squared deviation of each horizontal $H$-term average.

3. **Estimate pairs in that square.** Among the $H^2$ ordered pairs $d,e$, at most $(2r+1)H$ have $|d-e|\le r$. Bound their centered products in absolute value by one. For each other pair the shifted offset sets are disjoint. The product of the two indicators then tests one word on $2m$ offsets bounded by $H+r$, with uniform target $u^2$. Expanding the centered product gives the joint probability error and two single-word errors multiplied by $u$. Step 1 bounds their average absolute values over all starts, uniformly in $d,e$. Combining this with the deterministic shift estimate gives
   $$
   \mathbb E(F_N-u)^2\le C_{p,m,r}\left(H^{-1}+(H+r+1)(k+1)\rho^k+(H/N)^2\right).
   $$
   Taking $H=\max(1,\lfloor\rho^{-k/2}\rfloor)$ makes the right-hand side exponentially decreasing in $k$, up to the factor $k+1$. In particular $F_N\to u$ in mean square.

4. **Recover all prefixes on one event.** For each integer $l\ge1$, take $c=1+1/l$ and $N_i=\lfloor c^i\rfloor$. The squared errors have summable expectations along this sequence. Markov's inequality and the first Borel–Cantelli lemma give convergence almost surely along each such sequence. Intersect these countably many events. The raw counts $D_N F_N$ increase with $N$, and $D_{N_{i+1}}/D_{N_i}\to c^2$. For intermediate lengths this gives $u/c^2\le\liminf F_N\le\limsup F_N\le uc^2$. Let $l\to\infty$.

A specified odd residue forces an odd entry at one of the offsets. Each possible shift has at most $3^k$ such starts through the first $2^k$ rows, giving zero limiting frequency deterministically. There are countably many finite sets of offsets and residue prescriptions, so all their frequency statements hold on a common event of probability one. The lower bound for the empirical mean follows from $A_{n,j}\ge 2\,\mathbf 1_{A_{n,j}\equiv2\ (4)}$.

For sum probabilities of at least $37/200$, the single-realization law also forces the empirical mean to diverge when combined with the four-site growth certificate. [Proof](../growth/four-sites/README.md)

## Patterns spanning several rows

A finite collection of sites in different rows has an explicit joint limiting law. Specify each site by $(r,d)$, meaning column $j+d+r$ in row $n+r$ for a start $(n,j)$. Take $w$ large enough that $r+d<w$ for every site. Choose $w$ independent fair bits $b_0,\dots,b_{w-1}$. The limiting residue at $(r,d)$ is twice the bit

$$
\sum_{k=0}^r \binom rk b_{d+k} \pmod 2.
$$

This applies in expectation and almost surely for the empirical frequencies of starts. On a base row of even entries, addition and absolute difference give exactly the same second bit, the XOR of the parent bits. Induction gives the binomial formula. The $2^w$ base words of zeros and twos each have limiting frequency $2^{-w}$ and exhaust the starts up to a set of vanishing density. Thus a prescribed even space-time pattern has limiting frequency equal to the fraction of base words producing it. If the binary linear system is consistent and its coefficient matrix has rank $s$, the fraction is $2^{-s}$. Inconsistency gives zero. Prescribing an odd residue also has frequency zero. Arbitrary fixed relative horizontal offsets can be brought into the given indexing by a common horizontal shift, costing only $O(1/N)$ in a prefix of $N$ rows.

For a pair of adjacent parents and their common child, the four triples $(0,0,0),(0,2,2),(2,0,2),(2,2,0)$ each occupy one quarter of starts. Along the diagonal sites $(0,0),(1,0),\dots,(h-1,0)$, each new equation introduces its own new base bit with coefficient one, so all $2^h$ even tracks have equal frequencies. These frequencies average over triangular starts.

Lean verifies both the unconditional expected space-time frequency and the deterministic transfer from horizontal frequencies to space-time frequencies, in each case by counting compatible initial words. The rank expression follows by linear algebra. [Space-time proof](PascalSpacetime.lean)

## Checking the formal portion

Use the project's pinned formal-conjectures environment with the original statement module already built. Copy the three source files into that checkout and run the commands below from its root. The printed axiom lists cover both frequency statements and the finite quantitative estimate. The almost-sure argument is given above in steps 1–4. [Prerequisite Lean source](../PascalPartial.lean)

```sh
lake env lean -o .lake/build/lib/lean/PascalPartial.olean PascalPartial.lean
lake env lean -o .lake/build/lib/lean/PascalPatterns.olean PascalPatterns.lean
lake env lean PascalSpacetime.lean
```
