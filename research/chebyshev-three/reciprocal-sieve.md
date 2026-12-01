# A factor-count restriction for the Chebyshev congruence

Suppose a composite integer $n>1$ with $n\equiv11\pmod{12}$ satisfies the Chebyshev polynomial congruence. Let $k$ be its number of distinct prime factors, and let $d(k)$ be the distance from $k-1$ to the nearest multiple of 144. Then

$$
68{,}719{,}476{,}736\,d(k)<3k+65{,}315{,}056{,}508.
$$

This restricts the residue of $k$ even when the individual primes are arbitrarily large. In particular, $k\equiv1\pmod{144}$ whenever $k\le1{,}134{,}806{,}742$. A candidate with $k\equiv73\pmod{144}$ needs at least $1{,}627{,}495{,}756{,}162$ distinct prime factors. The full primality conjecture remains open. [Original question](https://math.stackexchange.com/questions/2615963/a-congruence-involving-chebyshev-polynomials) · [Lean corollaries from the polynomial congruence](ChebBillionCorollary.lean)

## Proof

Write $Q=2^{36}$ and $B=2^{18}$. For either sign, let $S$ consist of the prime divisors having that sign. The positive primes are 11 modulo 12 and the negative primes are 1 modulo 12. Earlier tables bound the sum over $S$ of $E_B(p)=\max(0,\lceil Q/p\rceil-B)$ by $29{,}050{,}799{,}676$ for the positive sign and $21{,}485{,}280{,}414$ for the negative sign. [Residue classes and table bounds](wide-count.md)

To lower the common weight from $v$ to $w$, define $E_w$ by the same formula and take $T=\lfloor Q/w\rfloor+1$. For $p\ge T$ the new excess vanishes. For $p<T$ it increases by at most $v-w$. It suffices to bound the number of elements of $S$ below $T$.

Choose $m$ from 385, 5,005, 85,085, 1,616,615 and 37,182,145. These are products of consecutive primes starting at 5, all coprime to 12. For a prime $p\in S$ coprime to $m$, the pair $(\lfloor p/(12m)\rfloor,p\bmod m)$ uniquely determines $p$. The Chinese remainder theorem fixes its residue modulo $12m$, and the quotient selects the block. Every exceptional prime divides $31!$ and is at most 31. Thus a valid upper bound at each cutoff is

$$
C(T)=\min_m\left[(\lfloor T/(12m)\rfloor+1)\varphi(m)+32\right].
$$

Starting at $v=B$, take $w=\max(1,v-\max(1,\lfloor v/64\rfloor))$, add $(v-w)C(T)$ to the previous excess bound, and replace $v$ by $w$. After 625 steps the weight is 3 and the total increase is $36{,}264{,}256{,}832$. Lean checks the arithmetic with its kernel. [Independent integer calculation](verify_tail.py)

Let $P$ and $N$ be the sums of the positive and negative cofactors $n/p$. The two bounds give

$$
QP\le n(3k+65{,}315{,}056{,}508),\qquad
QN\le n(3k+57{,}749{,}537{,}246).
$$

Squarefreeness and the local cofactor congruences give $P-N=1+nt$ for an integer $t$. The squared-modulus calculation gives $t\equiv1-k\pmod{144}$. For $t\ge0$ the positive cofactor bound gives $Qt<3k+65{,}315{,}056{,}508$. For $t\le0$ use $n|t|=N-P+1$ and the negative cofactor bound. The difference between the two constants, multiplied by $n\ge11$, exceeds $Q$, so the same strict inequality holds for $Q|t|$. Finally $d(k)\le|t|$. [Squared-modulus argument](factor-counts.md)

## Reproducing the checks

Run `python3 research/chebyshev-three/verify_tail.py` to reproduce the arithmetic. For the polynomial corollaries, use the formal-conjectures checkout and finite-field module described in the setup, then compile the pinned single-file reduction and the corollary. [Setup](README.md) · [Single-file Lean reduction](https://github.com/Oceanswave/open-math-agents/blob/7b6c4e7e36861f6616ebb866a25cb5cc9a34ff9a/reductions/mse-2615963.R3.H2.R3.lean)

~~~sh
git fetch https://github.com/Oceanswave/open-math-agents.git refs/heads/codex/signed-cofactor-650
git show '7b6c4e7e36861f6616ebb866a25cb5cc9a34ff9a:reductions/mse-2615963.R3.H2.R3.lean' > "$FC/ChebBillionCertificate.lean"
cp research/chebyshev-three/ChebBillionCorollary.lean "$FC/"
cd "$FC"
lake env lean -o .lake/build/lib/lean/ChebBillionCertificate.olean ChebBillionCertificate.lean
lake env lean ChebBillionCorollary.lean
~~~
