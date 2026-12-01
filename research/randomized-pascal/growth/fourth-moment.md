# Fourth moments of the randomized Pascal triangle

Put $p_*=(4-\sqrt{10})/8\approx0.104715292479$. For each fixed $p_*\le p\le1$, the mean of $A_{n,j}^4$ over the first $N$ rows of the randomized Pascal triangle tends to infinity almost surely and in expectation. The endpoint $p=p_*$ is included. Since entries are nonnegative integers, the same divergence holds for every real moment of order at least four. [Original question](https://mathoverflow.net/questions/479618) · [Lean proof of the pair and finite-row inequalities](lean/PascalFourthMoment.lean)

For $p_*<p<1/2$, the expected sum of fourth powers in row $n$ is at least $r^n$, where $r=\sqrt{1+32p(1-p)}-1>1$. For $1/2\le p\le1$, a lower bound is $2^n$. At $p=1/8$ the first formula gives $r=3/\sqrt2-1>1$.

A two-update estimate lowers the fourth-moment threshold to approximately $0.094476850877$ and gives exponential expected row growth throughout the enlarged range. [Two-update inequality and exact verifier](two-step/README.md)

## A pair of parents

If $a,b$ are adjacent entries, their child's expected fourth power is $U=p(a+b)^4+(1-p)(a-b)^4$. For any real $r$ there is an exact identity

$$
\begin{aligned}
(2-r)\{2U-r(a^4+b^4)\}={}&[(2-r)(a^2+b^2)-4(1-2p)ab]^2\\
&+[(2-r)(8+2r)-16(1-2p)^2]a^2b^2 .
\end{aligned}
$$

For $0\le p<1/2$, the stated value of $r$ makes the second term vanish and gives $r<2$. Thus $2U\ge r(a^4+b^4)$. For $p\ge1/2$, direct expansion gives $U\ge a^4+b^4$ when $a,b\ge0$. Sum over all adjacent pairs of the zero-padded row. Each parent occurs twice, and the two boundary children are unaffected by their coins. Iterating the resulting conditional expectation inequality from the unit seed proves the exponential row estimates.

At $p=p_*$ the factor is exactly 1 and the defect is
$$
2U-a^4-b^4=(a^2+b^2-\sqrt{10}\,ab)^2.
$$
It is strictly positive for every nonzero pair of nonnegative integers. When $ab>0$, equality would express the irrational number $\sqrt{10}$ as the rational $(a^2+b^2)/(ab)$. When only one entry is positive, the square is already positive. Lean verifies this endpoint assertion as well.

## A finite-scale estimate at the one-update threshold

There is an explicit estimate using only one generation of coins and the parity pattern of Pascal's triangle. At $p=p_*$ put $X=a^4+b^4$ and $D=2U-X$. For every occupied integer pair, $14XD\ge1$. To see this, multiply $a^2+b^2-\sqrt{10}ab$ by its conjugate. The product is a nonzero integer. Its square is at least one, and $(a^2+b^2+\sqrt{10}ab)^2\le14X$. Lean verifies both inequalities. [Integer gap proof](lean/PascalFourthGap.lean)

Let $s_n$ be the expected sum of fourth powers in row $n$ and let $m_n$ be the number of odd entries in that row. At least $m_n$ parent pairs are occupied, since each odd entry is the left parent of a distinct pair. Apply Cauchy–Schwarz over both the random coins and the parent-pair positions. The sum of the expected $X$ values is $2s_n$, and the sum of the expected $D$ values is $2(s_{n+1}-s_n)$. Hence $m_n^2\le56s_n(s_{n+1}-s_n)$ and $s_{n+1}^2-s_n^2\ge m_n^2/28$. The parity pattern is deterministic with $m_n=2^{\operatorname{popcount}(n)}$. Each of the first $k$ binary digits contributes a factor $1+4$ when summing $m_n^2$ for $0\le n<2^k$. It follows that $s_{2^k}\ge\sqrt{1+5^k/28}$ for every $k\ge0$. [Parity calculation](../proof.md)

## Divergence of the empirical fourth moment

For $p<1$, suppose a subsequence of prefix averages of fourth powers stays bounded. The laws of adjacent parents at a uniformly sampled site along this subsequence are tight, since their fourth moments are bounded. Passing to a subsequence yields nonnegative integer-valued parents $(A,B)$ with equal marginal laws of finite fourth moment. The child $Y$, obtained by an independent $p$-coin from these parents, has this same marginal law. These relations hold almost surely by the bounded-indicator and dyadic variance argument for stationary window laws. Moreover, the residue-frequency theorem gives $\Pr(A\equiv2\bmod4)=1/2$. [Stationary window argument](sample-paths.md) · [Residue-frequency theorem](../blocks/README.md)

Consequently $\mathbb E[2Y^4-A^4-B^4]=0$. For $p>p_*$ the conditional expectation of this expression is bounded below by $(r-1)(A^4+B^4)$, using $r=2$ when $p\ge1/2$. Its expectation is positive. At the endpoint the strictly positive defect on nonzero integer pairs gives the same contradiction. So the prefix fourth moment diverges almost surely, and Fatou's lemma gives divergence in expectation. The case $p=1$ follows directly from the deterministic row estimate.

## Lean verification

The local inequality and strict endpoint defect are in [PascalFourthMoment.lean](lean/PascalFourthMoment.lean). The probability proof separates the fresh Bernoulli coin from the finite history of its parents. Summing over the row counts each parent twice. The theorem `expected_row` then gives the exponential lower bound from the unit seed, and `expected_prefix_diverges` proves divergence in expectation for every $p>p_*$. Both theorems use only `propext`, `Classical.choice`, and `Quot.sound`. The almost-sure conclusion and the limiting claim at the endpoint use the stationary-window argument above. [PascalFourthRows.lean](lean/PascalFourthRows.lean)

To check both files in the pinned environment, run `lake build PascalFourthRows` from the [Lean package directory](lean).
