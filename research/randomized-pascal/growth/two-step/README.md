# Fourth moments from three parents and two updates

Let $q=1181/12500$, $g=10001/10000$, and $p_0=q g^{-1/3}\approx0.094476850877$. At every fixed bias $p_0\le p\le1$, the fourth moment of a uniformly sampled site in the first $N$ rows tends to infinity in expectation. The empirical fourth moment of a single triangle also diverges almost surely. The expected sum of fourth powers in a row grows at least exponentially, including at $p_0$. Since the entries are nonnegative integers, the prefix divergence holds for every real moment of order at least four. [One-update bound](../fourth-moment.md) · [Original problem](https://mathoverflow.net/questions/479618)

## The two-update inequality

Start with three adjacent nonnegative real entries $a,b,c$. Let $L$ be the sum or absolute difference of $a,b$, and $R$ the sum or absolute difference of $b,c$, using independent coins. A third independent coin combines $L,R$ into $Z$. Write $V_p=\mathbb E[Z^4\mid a,b,c]$. For every $q\le p\le21/200$ the following inequality holds on the entire nonnegative octant.

$$
V_p(a,b,c)\ \ge\ g W(a,b,c),\qquad
W=\frac{24348a^4+51304b^4+24348c^4}{100000}.
$$

The verifier expands the eight outcomes. In each of the six orders of $a,b,c$, every fourth power is the fourth power of a linear form. Write $p=(9448X+10500Y)/(100000(X+Y))$ with $X,Y\ge0$ and $X+Y>0$. Multiplying $V_p-gW$ by $100000\cdot10000\cdot[100000(X+Y)]^3$ gives a polynomial with integer coefficients. It is cubic in $X,Y$ and quartic in the parent entries.

For each order, the starting cone has the three generators corresponding to the successive differences of its sorted coordinates. On a cone with generators $r_1,r_2,r_3$, write the parent vector as $\sum_i t_i r_i$ with $t_i\ge0$. For each of the four cubic coefficients, the verifier checks the 15 quartic coefficients in $t_1,t_2,t_3$. It omits their common positive multinomial factors. Nonnegative coefficients prove the inequality on that cone. Otherwise it replaces one of two generators by their sum and checks both possible replacements. These children cover the parent cone by distinguishing which of the two original coefficients is larger. The six orders use 138, 18, 10, 10, 18 and 138 terminal cones, respectively. The checker uses integers and rational numbers throughout. Run `python3 verify.py` from this directory. [Exact verifier](verify.py)

For $0<p<q$, each head probability is $p/q$ times its value at $q$, and each tail probability is at least that multiple. Keeping the excess for the outcome in which the first coin is tails and the other two are heads gives

$$
V_p\ \ge\ (p/q)^3 V_q+p^2(1-p/q)(|a-b|+b+c)^4
\ \ge\ [g(p/q)^3+p^2(1-p/q)]W .
$$

The second inequality uses $|a-b|+b+c\ge\max(a,b,c)$. The square-bracketed gain is strictly greater than one throughout $[p_0,q)$. At $p_0$ its first term equals one and its second term is positive.

## Lean verification

The theorem `PascalTwoStep.two_step_gain` proves the uniform inequality for arbitrary nonnegative real parents throughout the closed bias interval. Theorems `below_gain` and `below_strict` verify the extension to the algebraic lower endpoint. The soundness theorem for quartic subdivision handles each split, and Lean evaluates the integer certificates in its kernel. All three results use only `propext`, `Classical.choice`, and `Quot.sound`. From the [Lean package directory](../lean), run `lake build +PascalTwoStep`. [Two-step theorems](../lean/PascalTwoStep.lean) · [Subdivision proof](../lean/PascalQuartic.lean)

The stochastic theorem `PascalTwoRows.expected_prefix` proves divergence in expectation for the actual Bernoulli triangle throughout $p_0\le p\le1$. It separates the two first-generation coins and the grandchild coin from the parent history, proves a two-row recurrence, then sums along the even rows. The result uses the same three axioms. Run `lake build +PascalTwoRows` to check it and its dependencies. The almost-sure result uses the stationary-window proof below. [Stochastic Lean proof](../lean/PascalTwoRows.lean)

## Expected row sums and almost-sure prefix means

Let $S_n$ be the sum of fourth powers in row $n$. Sum the local inequality over all triples of its zero padding. Each parent appears in all three positions, and their weights sum to one. Zero padding reproduces both boundary updates exactly. Thus $\mathbb E S_{n+2}\ge G\mathbb E S_n$ with $G>1$ on the indicated interval. Both initial row sums are positive. The resulting exponential lower bound dominates the quadratic normalization of the prefix. For $p\ge21/200$ the one-update theorem gives exponential growth directly. [One-update theorem](../fourth-moment.md)

For the almost-sure assertion, suppose some subsequence of prefixes has bounded fourth moment. The empirical laws of three consecutive parents along that subsequence are tight. Take a further subsequence with a limiting triple $(A,B,C)$. Its three marginal laws coincide, have finite fourth moment, and give positive probability to nonzero entries by the modulo-four frequency theorem. [Residue frequencies](../../blocks/README.md)

The two-step child of this limiting triple has the same marginal law. To see this, test the grandchild against each singleton indicator. Conditional on row $n$, discrepancies between the actual and conditional indicator have mean zero. Starts at distance at least two use disjoint fresh coins, so the variance of their sum is $O(n+1)$. The expected sum of the absolute row discrepancies through $N$ is $O(N^{3/2})$. Markov's inequality and Borel–Cantelli on dyadic prefixes give almost-sure convergence to zero after division by $N(N+1)/2$ for every singleton. The absolute row sums are nonnegative, which extends the conclusion between dyadic prefixes. Shifting the prefix by two rows and one column changes $O(N)$ observations. This proves the marginal identity for all singletons simultaneously. [Stationary window argument](../sample-paths.md)

Writing $m=\mathbb E A^4$, the marginal identities give $\mathbb E Z^4=m$ and $\mathbb E W(A,B,C)=m$. The local inequality now forces $m\ge Gm$ with $0<m<\infty$, a contradiction. On the upper bias range one uses the one-update argument already proved, including the deterministic endpoint $p=1$.
