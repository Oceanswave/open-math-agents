# Divergence of the mean for biases above 0.1774783

For each fixed sum probability

$$p>\frac{23084897229377}{130071719125877}\approx 0.177478220358,$$

the ordinary arithmetic mean over the first $N$ rows of the randomized Pascal triangle tends to infinity in expectation and almost surely. The certificate leaves the endpoint and smaller positive biases unresolved. [Original question](https://mathoverflow.net/questions/479618)

For $71/400\le p\le9/50$, the expected sum $S_n$ of row $n$, numbered from the singleton seed, satisfies

$$\mathbb E S_n\ge\frac{1066666565}{1876022007}\left(\frac{10001}{10000}\right)^n.$$

The preceding certificate covers $9/50\le p\le1$. Taken together they give the same growth factor throughout $[71/400,1]$ with uniform prefactor $100000007/200940797$. [Preceding interval](interval-180.md)

## The local inequality

A four-entry potential $P$ and antisymmetric flux $H$ use the 100 integer features in the certificate. For each ordering of five neighboring parents, the first and last four form windows $L$ and $R$. Let $Y$ be their four children. With $r=10001/10000$, the local inequality is

$$\mathbb E P(Y)\ge r\left(\frac{P(L)+P(R)}2+H(L)-H(R)\right).$$

Two candidate potentials each failed just one control, on different parent orderings. Their positive linear combination with weights 25 and 7 passed both exceptional cases. The released certificate checks the combined potential directly on every case. For each of 60 orderings up to reversal, it tests five laws: choose a uniformly random subset of size $k$, bias the coins there at $9/50$, and use $71/400$ elsewhere. Independently mixing the low and high biases gives all intermediate common biases. The 300 controls use 654,904 certified leaves. [Coefficients](p01775/certificate.json) · [Cone witnesses](p01775/cones.json.gz) · [Proof of the cone test](README.md)

On the nonnegative simplex the minimum of $P$ is $3444274123/8$, checked on 45,205 rays. The singleton seed has total potential $6399999390$. Every row entry appears in four windows. Thus for the row potential $\Phi$ and mass $S$,

$$\frac{3444274123}{2}S\le\Phi\le11256132042 S.$$

The flux cancels on summing over a padded row, giving the expected-row estimate. A bounded subsequence of empirical prefix means would give a stationary window law with finite positive mean. Positive coercivity and the strict growth factor contradict stationarity. [Stationary-law argument](../sample-paths.md) · [Positivity from residue frequencies](../../blocks/README.md)

## Biases just below 71/400

The maximum one-sided coordinate slopes of $P$ are $1444827660,1807051425,1807051425,1444827660$. Their sum is $6503758170$. Put $M=3444274123/2$ and $A=(71/400-p)6503758170/(1-p)$. The corrected potential $\Phi-AS$ grows by at least the factor $(rM-2A)/(M-A)$. This factor exceeds one when $A<M(r-1)$, which yields the strict threshold above. The same correction rules out a stationary law with finite positive mean. [Coupling derivation](coupling.md) · [Lean verification of the corrected rate](../lean/PascalBiasCoupling.lean)

Run both checks in this directory using Python 3.10 or newer. They use exact integer and rational arithmetic.

```sh
python3 verify.py p01775
python3 coupling.py p01775
```
