# Randomized Pascal triangle at sum probability 0.177

For each fixed sum probability $p>220796675173/1247586717133$ (approximately $0.17697902049$), the ordinary arithmetic mean of the entries in the first $N$ rows tends to infinity in expectation and almost surely. For $177/1000\le p\le 1$, the expected mass $S_n$ of the row at depth $n$, starting with a single one, satisfies

$$\mathbb E S_n\ge \frac{200000000}{416342756}\left(\frac{10001}{10000}\right)^n.$$

The new certificate covers $[177/1000,71/400]$. The earlier result supplies the rest of the interval with a larger prefactor. [Previous interval](interval-1775.md) · [Original question](https://mathoverflow.net/questions/479618)

## Local proof

The certificate specifies a four-entry potential $P$ and an antisymmetric flux $H$ using 178 integer features. Write $L$ and $R$ for the overlapping four-entry windows of five consecutive parents and $Y$ for their four children. At $r=10001/10000$ the certificate establishes

$$\mathbb E P(Y)\ge r\big((P(L)+P(R))/2+H(L)-H(R)\big).$$

For each of the 60 orderings up to reversal, the proof checks all five possibilities for the number of coins using the higher bias, averaging over subsets of that size. Independent mixing of the two coin biases gives the whole interval. An exact integer replay checked 1,097,705 leaves across the 300 controls. [Coefficients](p0177/certificate.json) · [Cone witnesses](p0177/cones.json.gz) · [Verification method](README.md)

Summing over the zero-padded row cancels the flux. The normalized minimum of $P$ on the nonnegative simplex is $159014335/12$. Each entry occurs in four windows, giving $M S\le\Phi\le416342756 S$ for row potential $\Phi$, mass $S$, and $M=159014335/3$. The singleton seed has potential $200000000$. Iteration gives the expected-mass bound. If empirical prefix means had a bounded subsequence, the corresponding window laws would yield a stationary law of finite positive mean. Strict potential growth excludes that law. [Stationary-law argument](../sample-paths.md) · [Positive mean from residue frequencies](../../blocks/README.md)

## Extending below 0.177

The maximum one-sided slopes in the four coordinates are $46205643,57762567,57762567,46205643$. Write $G$ for their sum. For $p<177/1000$ put $A=G(177/1000-p)/(1-p)$. The corrected potential $\Phi-AS$ has expected growth factor at least $(rM-2A)/(M-A)$ while $A<(r-1)M$. This gives the stated strict threshold and excludes the same finite-mean stationary laws. [Coupling proof](coupling.md) · [Lean arithmetic proof](../lean/PascalBiasCoupling.lean)

To reproduce the two checks with Python 3.10 or later, run the following commands from this directory.

```sh
python3 verify.py p0177
python3 coupling.py p0177
```
