# Factor counts in the Chebyshev primality congruence

Suppose a composite integer $n>1$ passes the original Chebyshev polynomial congruence. Write $k$ for its number of distinct prime factors. If $k=5$, then $n\equiv1\pmod{12}$ and $5\nmid n$. In particular its smallest prime factor is at least seven. More generally, whenever $k\le650$ the following restrictions hold. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials) · [Lean proofs from the polynomial congruence](ChebCountLift.lean)

| Residue of the candidate | Necessary factor count |
| --- | --- |
| $n\not\equiv1\pmod 3$ | $k\equiv1\pmod9$ |
| $n\equiv3\pmod4$ | $k\equiv1\pmod{16}$ |
| $n\equiv11\pmod{12}$ | $k\in\{145,289,433,577\}$ |

For the class $n\equiv11\pmod{12}$, the modulus 144 continues to hold through 151,323 distinct factors. [Extended bound](wide-count.md)

There is also a conclusion for arbitrarily large $k$. The finite-field reduction gives an odd squarefree $n$ and a sign $\epsilon_p$ for each prime divisor. A positive sign requires $p-1\mid n-1$ and $p+1\nmid n-1$. A negative sign requires the opposite conditions. The corresponding cofactor satisfies $n/p\equiv\epsilon_p\pmod p$. Thus $Z=\sum_{p\mid n}\epsilon_p n/p$ equals $1+nt$ for an integer $t$. The new restriction is
$$
t\equiv 1-k\pmod{d^2}
$$
for $d=3$ if $n\equiv2\pmod3$, for $d=4$ if $n\equiv3\pmod4$, and for $d=12$ if $n\equiv11\pmod{12}$. The congruence applies even when $Z$ is large. [Signed cofactor identity](../../reductions/mse-2615963.R3.H2.R3.lean)

## Why the modulus squares

Take $d=3$ or $4$ in the respective class. Every prime divisor is a unit congruent to $1$ or $-1$ modulo $d$. Since $d\nmid n-1$, the allowed period forces $a_p=-\epsilon_p p\equiv1\pmod d$. Let $T=\prod_{p\mid n}a_p$. Squarefreeness gives $|T|=n$. The congruences $T\equiv1$ and $n\equiv-1\pmod d$ force $T=-n$. Put $y_p=\epsilon_p n/p$. Now $a_py_p=T$, so $y_p\equiv1\pmod d$ as well.

For numbers $a,b$ congruent to one modulo $d$, the product $(a-1)(b-1)$ vanishes modulo $d^2$. Consequently
$$
T\equiv 1+\sum_p(a_p-1),\qquad (a_p-1)+y_p\equiv T\pmod{d^2}.
$$
Sum the second congruence and substitute the first to obtain $Z\equiv1+(k-1)T\pmod{d^2}$. Substituting $Z=1+nt$ and $T=-n$, then cancelling $n$, gives the asserted restriction on $t$. The moduli 9 and 16 are coprime, giving modulus 144 in their common class.

Through 650 factors the previously checked reciprocal bounds give $Z=1$, so $t=0$. A composite multiple of three already requires more than 5,421 factors. These two facts give the first two rows of the table. In the last row, $k\ge5$ and the only values at most 650 that are one modulo 144 are the four displayed. For $k=5$, the first two rows force $n\equiv1\pmod{12}$ because $n$ is odd. Both 4 and 6 then divide $n-1$, which rules out 5 as a factor. [Bound for multiples of three](README.md)

To reproduce the Lean check, first build the certificate and finite-field modules as described in the companion README. Compile the corollary as an importable module and then check the new file. The file on this branch uses the preceding certificate exactly as pinned here. [Build instructions](README.md)

~~~sh
cp research/chebyshev-three/ChebCountLift.lean "$FC/"
cd "$FC"
lake env lean -o .lake/build/lib/lean/ChebThreeCorollary.olean ChebThreeCorollary.lean
lake env lean ChebCountLift.lean
~~~
