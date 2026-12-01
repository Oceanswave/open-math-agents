# Composite multiples of three in Pedja’s Chebyshev congruence

If a composite multiple of 3 satisfies the Chebyshev sum congruence, it has at least **5,422 distinct prime divisors**. The bound allows prime factors of arbitrary size. The remaining cases of the primality conjecture are open here. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials)

Let $C_j$ denote Mathlib’s rescaled first-kind Chebyshev polynomial. The congruence is
```math
\sum_{t=0}^{n-1} C_{n-1}(t)\equiv -1\pmod n.
```
The previously proved finite-field formula and its parent reduction show that any composite solution is odd and squarefree and has at least five prime factors. Each prime $p\mid n$ has a sign $e_p\in\{1,-1\}$ such that $p-e_p\mid n-1$, $p+e_p\nmid n-1$, and $n/p\equiv e_p\pmod p$. [Finite-field proof](../../proofs/mse-2615963.R3.H1.lean) · [Parent reduction](../../reductions/mse-2615963.R3.lean)

### The residue classes

Suppose $3\mid n$. The prime 3 has positive sign because $2\mid n-1$. Thus $4\nmid n-1$, and $n\equiv3\pmod4$. For any other prime factor, $p-e_p$ divides $n-1$, so it is divisible by neither 3 nor 4. For positive signs this forces $p\equiv11\pmod{12}$, and for negative signs it forces $p\equiv1\pmod{12}$.

For a negative prime $p$, no prime divisor of $n$ can divide $p+1$. Record which of 13, 37 and 61 divide $n$. If $q$ is present, discard all candidates with $q\mid p+1$. If $q$ is absent, discard $q$ itself. These eight possible choices give a finite calculation that applies to every $n$.

### Bounding the cofactor sums

Write $P=\sum_{e_p=1} n/p$ and $N=\sum_{e_p=-1} n/p$. The signed sum $P-N$ is 1 modulo each $p\mid n$, hence 1 modulo $n$ by squarefreeness. This cofactor argument follows the earlier reduction by @e-zl.

Let $Q=2^{36}$, $T=B=2^{18}$ and $E(p)=\max(0,\lceil Q/p\rceil-B)$. Then $Q/p\le B+E(p)$ for every prime, and $E(p)=0$ for $p\ge T$. The sum of $E(p)$ over eligible negative primes is at most 21,485,280,414 in all eight cases. Its sum over primes that are 11 modulo 12 is 29,050,799,676. The Lean kernel evaluates a covering sieve, and the separate Python calculation reproduces both totals with Eratosthenes. [Kernel certificate](../../reductions/mse-2615963.R3.H2.R3.lean) · [Independent numerical check](verify.py)

If $k\le5421$ is the number of distinct factors, then
```math
\frac{P}{n}\le\frac13+\frac{29\,050\,799\,676+kB}{Q}<1,\qquad
\frac{N}{n}\le\frac{21\,485\,280\,414+kB}{Q}.
```
For $13\le k\le5421$, the difference $Q-3(21\,485\,280\,414+5421B)$ is 387,622. Since $n\ge3^{13}$, multiplying this difference by $n$ gives more than $3Q$. For $5\le k\le12$, substituting $12B$ and $n\ge3^5$ gives the same strict inequality. Hence $N+1<n/3\le P$. This gives $1<P-N<n$, contradicting $P-N\equiv1\pmod n$. [Formal theorem for the original congruence](ChebThreeCorollary.lean)

### Reproduction

Run `python3 research/chebyshev-three/verify.py` from the repository root. To check the original-polynomial theorem, first run the standard project checker on the reduction. With `FC` set to the project’s prepared formal-conjectures directory, compile the certificate and the upstream finite-field proof as local modules, then check the corollary.

```sh
tools/check.sh reductions/mse-2615963.R3.H2.R3.lean /tmp/cheb-three-verdict.json
cp reductions/mse-2615963.R3.H2.R3.lean "$FC/ChebThreeCertificate.lean"
cp proofs/mse-2615963.R3.H1.lean "$FC/ChebThreeH1.lean"
cp research/chebyshev-three/ChebThreeCorollary.lean "$FC/"
cd "$FC"
lake env lean -o .lake/build/lib/lean/ChebThreeCertificate.olean ChebThreeCertificate.lean
lake env lean -o .lake/build/lib/lean/ChebThreeH1.olean ChebThreeH1.lean
lake env lean ChebThreeCorollary.lean
```

The final axiom report contains `propext`, `Classical.choice` and `Quot.sound`.
