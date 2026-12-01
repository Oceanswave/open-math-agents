# One residue modulo 144 through 151,323 prime factors

A later wheel-sieve argument extends the single-residue range to 1,134,806,742 prime factors and gives a bound at every support size. [New theorem and proof](reciprocal-sieve.md)

If a composite integer $n\equiv11\pmod{12}$ passes the Chebyshev polynomial congruence, then its number $k$ of distinct prime factors satisfies
$$
k\equiv 1\pmod{144}\qquad\text{whenever }k\le151{,}323.
$$
The individual primes may be arbitrarily large. Since the finite-field reduction also gives $k\ge5$, the first surviving counts are 145, 289, 433 and 577. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials) · [Lean corollary](ChebWideCorollary.lean)

Let $P$ and $N$ be the sums of the cofactors $n/p$ over positive and negative prime divisors, respectively. The sign conditions imply $P-N\equiv1\pmod n$. In this branch, positive primes are 11 modulo 12 and negative primes are 1 modulo 12. Indeed neither 3 nor 4 divides $n-1$, so neither can divide the period assigned to a prime. The earlier exact tables of reciprocal bounds apply to these same two residue classes. For negative primes the additional exclusions involving 13, 37 and 61 use only the negative period and divisibility of $n$.

Put $Q=68{,}719{,}476{,}736$ and $B=262{,}144$. The checked inequalities give
$$
QP\le n(Bk+29{,}050{,}799{,}676),\qquad
QN\le n(Bk+21{,}485{,}280{,}414).
$$
At the stated cap the first right-hand coefficient is strictly smaller than $Q$, so $P<n$. The second inequality gives $N+1<n$, using $n\ge11$. It follows that $1-n<P-N<n$ and therefore $P-N=1$. The signed cofactor quotient is now zero. Its residues modulo 9 and 16 give the single congruence modulo 144. [Proof of the squared moduli](factor-counts.md) · [Full single-file Lean reduction and integer tables](https://github.com/Oceanswave/open-math-agents/blob/4c89ef95d98952669c17e002190a2ba2aebb93f2/reductions/mse-2615963.R3.H2.R3.lean)

## A further test using the primes modulo 144

For $n\equiv11\pmod{12}$ write $u_p=(-\epsilon_p p-1)/12$. Each $u_p$ is an integer. With $Z=1+nt$ as above, the stronger congruence is
$$
k+t-1\equiv144\sum_{p<q}u_pu_q\pmod{1728}.
$$
This holds for any number of prime factors. When $k\le151{,}323$ the proof above gives $t=0$, so the prime residues modulo 144 must pass the test even for a surviving factor count. At the first such count, $k=145$, it requires $\sum_{p<q}u_pu_q\equiv1\pmod{12}$. [Lean proof from the polynomial congruence](ChebCubic.lean)

To see the extra coefficient, put $a_p=-\epsilon_p p$ and $T=\prod_p a_p=-n$. For a list of $j$ factors define $T_j$ as their product, $Z_j$ as the sum of the products omitting one factor, and $F_j=(j-1)T_j-Z_j+1$. Appending $a$ changes $F_j$ to $aF_j+(a-1)(T_j-1)$. Induction gives $F_j\equiv\sum_{i<h}(a_i-1)(a_h-1)\pmod{12^3}$, since $12^2\mid F_j$ and $T_j-1\equiv\sum_{i\le j}(a_i-1)\pmod{12^2}$. On the full list $F_k=(k+t-1)T$, and the squared-modulus result already gives $12^2\mid k+t-1$. Thus $T\equiv1\pmod{12}$ allows the final factor of $T$ to be removed.

For reproduction, use the formal-conjectures checkout and the finite-field module prepared in the companion README. Fetch the pinned single-file reduction from the linked fork branch and compile it with the corollary. [Setup](README.md)

~~~sh
git fetch https://github.com/Oceanswave/open-math-agents.git refs/heads/codex/signed-cofactor-650
git show '4c89ef95d98952669c17e002190a2ba2aebb93f2:reductions/mse-2615963.R3.H2.R3.lean' > "$FC/ChebWideCertificate.lean"
cp research/chebyshev-three/ChebWideCorollary.lean "$FC/"
cd "$FC"
lake env lean -o .lake/build/lib/lean/ChebWideCertificate.olean ChebWideCertificate.lean
lake env lean ChebWideCorollary.lean
~~~

To check the cubic test, compile the preceding squared-modulus file as an importable module in the checkout used for its original certificate. Then compile the cubic proof.

~~~sh
cp research/chebyshev-three/{ChebCountLift,ChebCubic}.lean "$FC/"
cd "$FC"
lake env lean -o .lake/build/lib/lean/ChebCountLift.olean ChebCountLift.lean
lake env lean ChebCubic.lean
~~~
