# Divergence for sum probability at least 199/1000

For every $199/1000\le p\le1$, the mean of the entries in the triangular prefix tends to infinity almost surely and in expectation. In particular, this covers biases strictly below one fifth. The same finite certificate gives the quantitative expected-row estimate

$$
\mathbb E S_n\ \ge\ (1999998/3144394)(10001/10000)^n.
$$

Here $S_n$ denotes the sum of row $n$, starting with a single one in row zero. A four-site certificate extends the argument to $19/100\le p\le1$. [Four-site proof](../four-sites/README.md) [Original question](https://mathoverflow.net/questions/479618)

## Certificate and proof

Use the potential $P$ and flux $H$ defined by the 44 features and the three scalar coefficients in the certificate. Their definitions and the dyadic residue law are the same as in the one-fifth argument. The coefficients themselves differ. [Certificate](certificate.json) · [Definitions of the observables](../README.md) · [Residue law](../../blocks/README.md)

Set $p_0=199/1000$ and $r=10001/10000$. For each parent quadruple $a,b,c,d$, write $L=(a,b,c)$, $R=(b,c,d)$, and let $Y$ denote its three random children. The finite certificate verifies the local inequality

$$
\mathbb E_p[P(Y)\mid a,b,c,d]\ \ge\
 r\big((P(L)+P(R))/2+H(L)-H(R)\big).
$$

For each $i=0,1,2,3$, the verifier forces a uniformly chosen $i$-subset of the three coins to be heads and uses independent bias $p_0$ coins at the other positions. Multiplication by $6\cdot1000^3\cdot10000$ gives integer comparisons. Ordered nonnegative increments for the four parents reduce the check to a homogeneous piecewise linear expression in four variables. Cutting its normalized simplex by every sign-change plane and enumerating the nonnegative extreme rays covers each linear piece. Across all 24 parent orderings and four controls, the checker verifies 6,002,360 integer inequalities. The smallest cleared surplus on a primitive ray is 4,562,694,000,000,000. Independently force each of the three coins with probability $(p-p_0)/(1-p_0)$ to obtain any desired bias in $[p_0,1]$. Conditioning on how many coins were forced gives the verified mixture of the four controls.

For the singleton initial row the translate sum of $P$ is 1,999,998. Its absolute value for an arbitrary row is at most 3,144,394 times the row's mass by the triangle inequality. Summing the local inequality over the zero-padded row cancels the two flux terms. Iteration gives the expected-row bound above, and the last row alone suffices for divergence of the expected prefix mean.

For the almost-sure conclusion the verifier also checks
$$
\min_{x,y,z\ge0,\ x+y+z=1}P(x,y,z)=656594/3.
$$
On the normalized triangle, every cell of linearity has its vertices at intersections of two feature or coordinate planes with the normalization plane. The checker enumerates these intersections by integer cross products, then evaluates each vertex using exact fractions. The minimum is attained at $(1/3,1/3,1/3)$. Thus any hypothetical finite-mean limit of the empirical quadruple laws would have strictly positive expected $P$, because a typical triangle has limiting frequency one half of residue two. Stationarity would give $\mathbb E P\ge r\mathbb E P$, a contradiction. [Derivation of the stationary local law](../sample-paths.md)

## Reproduce the finite checks

From this directory, run the command below with Python 3 and NumPy installed. It prints the coercive lower bound, each ordering's ray count and minimum, and the final comparison count. The Python verifier uses exact integer and rational arithmetic. A separate Lean proof verifies the same transition inequality by 7,452 cone subdivisions and 7,548 leaf checks. It derives the expected-row estimate, divergence of the expected mean, and zero first-parent mean for a finite-mean law whose left, right, and updated triples have matching probabilities on each exact triple. The empirical compactness step in the almost-sure proof is given in the linked mathematical argument. [Verifier](../verify.py) · [Lean theorems](../lean/PascalAt199.lean) · [Lean build instructions](../lean/README.md)

```sh
python3 ../verify.py certificate.json
```
