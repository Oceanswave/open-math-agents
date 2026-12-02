# Divergence for sum probabilities of at least 37/200

The certificate at $177/1000$ proves divergence of the ordinary mean for each fixed sum probability above $220796675173/1247586717133$ (approximately $0.17697902049$). [Proof and certificate](interval-177.md)

The four-site certificate at $71/400$ proves divergence of the ordinary mean for every fixed $p>23084897229377/130071719125877$ (approximately $0.177478220358$). [Proof and reproducible certificate](interval-1775.md)

The interval from $9/50$ extends divergence of the ordinary arithmetic mean to every fixed $p>1737590360661/9654471777361$. [Certificate and proof](interval-180.md)

A second four-site certificate extends this range to $73/400$ and gives an explicit bound for the additional interval. [Extended range and certificate](interval-1825.md)

For the randomized Pascal triangle with independent sum probability $37/200\le p\le1$, let $S_n$ be the sum of row $n$, starting in row zero. Then

$$
\mathbb E S_n\ge \frac{200000014}{325095966}\left(\frac{10001}{10000}\right)^n .
$$

The mean of the entries in the first $N$ rows tends to infinity in expectation and almost surely. The proof uses a potential on four consecutive sites in each row. The accompanying integer certificate can be checked using the Python standard library. A separate Lean development establishes both the expected-mean theorem and a stationary-law obstruction for $p\ge199/1000$. [Original question](https://mathoverflow.net/questions/479618) · [Lean theorems](../lean/PascalAt199.lean)

## Four-site observables

Write $x=(x_0,x_1,x_2,x_3)$, $x^*=(x_3,x_2,x_1,x_0)$ and take the 75 rows $(f,A,B)$ of the certificate, where $f$ is an integer vector of length four. With scalar coefficients $e,b,g,h$ from the fields `ends`, `inner`, `end_flux`, `inner_flux`, respectively, put

$$
\begin{aligned}
P(x)&=2e(x_0+x_3)+2b(x_1+x_2)
       +\sum_f A\bigl(|f\cdot x|+|f\cdot x^*|\bigr),\\
H(x)&=2g(x_0-x_3)+2h(x_1-x_2)
       +\sum_f B\bigl(|f\cdot x|-|f\cdot x^*|\bigr).
\end{aligned}
$$

For five consecutive parents, let $L$ be their first four and $R$ their last four. Update the four adjacent pairs with fresh independent coins to obtain a window $Y$. With $r=10001/10000$, the local inequality is

$$
\mathbb E_p[P(Y)\mid\text{parents}]\ge
r\big((P(L)+P(R))/2+H(L)-H(R)\big).
$$

At the base bias $p_0=37/200$, verify five laws indexed by $i=0,\dots,4$. Choose a uniformly random subset of $i$ of the four positions, force heads there and use independent base-bias coins elsewhere. In the general case, independently force each position with probability $(p-p_0)/(1-p_0)$, then condition on how many positions were forced. This expresses the desired law as a convex combination of the five verified laws. [Coefficients](p0185/certificate.json)

## Checking every parent configuration

For each ordering of the five parent values, express them as successive sums of five nonnegative increments. Absolute differences of adjacent parents are linear on this cone. Expand the potential, flux and all sixteen child outcomes, and clear denominators. Each control inequality now has the form $\ell(x)+\sum_j w_j|f_j\cdot x|\ge0$ in the increments. Reversing the parent order preserves the potential and reverses the flux, interchanging $L$ and $R$. The 120 orders thus give 60 distinct checks per control.

The certificate divides each nonnegative cone into smaller cones. At a split, two generating rays $u,v$ and a positive combination $a u+b v$ are specified. Replacing $u$ by the new ray in one child, and $v$ by it in the other, covers the parent cone. Indeed, for coefficients $s,t\ge0$ of $u,v$, subtract $\min(s/a,t/b)$ times the combination; at least one original coefficient becomes zero. Rescaling the new ray leaves its cone unchanged.

At each leaf, a positive-weight absolute form whose sign varies across generators is bounded below by a linear multiple of the form. The verifier checks that the absolute slope is at most one. Forms of fixed sign are already linear. For a negative-weight absolute form, the triangle inequality bounds it below at any nonnegative combination of rays by the same combination of its values at those rays. It therefore suffices to check the resulting lower expression on the five generators. All slope and generator checks use integers. The supplied trees prove all 300 controls in 49,609 leaves. [Cone witnesses](p0185/cones.json.gz) · [Verifier](verify.py)

## From the local bound to the two limit theorems

Sum $P$ over all translates in the zero-padded row. The two flux sums cancel. Pairs with a zero outside the support propagate the remaining parent identically under either outcome, so the same calculation covers the boundary. The singleton row gives 200,000,014. The absolute value of the sum of $P$ on any nonnegative row is at most 325,095,966 times the row mass by the triangle inequality. Iterating the local inequality proves the displayed row estimate. The last row alone then gives divergence in expectation for the prefix mean.

For the almost-sure assertion one also needs a positive lower bound for the potential. The exact minimum of $P$ on $x_i\ge0$, $\sum_i x_i=1$ is $28{,}821{,}129/2$. Each feature plane cuts the simplex into cells of linearity. Every vertex comes from three independent feature or coordinate boundary planes and the normalization plane. The verifier enumerates the oriented nonnegative null directions by signed minors, then checks every distinct ray using rational arithmetic. There are 13,223 such rays.

A bounded subsequence of prefix means would yield a limiting distribution of five consecutive parents with finite coordinate means. The left four, the right four and the independently updated four would have identical laws. For completeness, for each exact four-tuple subtract its conditional probability from its actual child-window indicator. In a fixed row the centered indicators are independent conditional on the row at horizontal separation at least four. Their row sum has variance $O(n+1)$. The expected sum of absolute row errors through height $N$ is $O(N^{3/2})$, yielding an almost-sure vanishing prefix error by Markov's inequality and dyadic enclosure. Shifted boundary terms cost $O(1/N)$, and bounded coordinate means give tightness on the countable space of five-tuples. Passing to the limit yields the stated equality of laws. [Full compactness argument for the same update](../sample-paths.md)

For $p<1$, almost surely half the entries have residue two modulo four, so the limiting first coordinate has positive mean. The positive lower bound for $P$ implies $\mathbb E P(L)>0$. Integrating the local inequality against the limiting law cancels the flux and gives $\mathbb E P(L)\ge r\mathbb E P(L)$, a contradiction. The case $p=1$ follows directly from the deterministic row sums $2^n$. [Proof of the residue frequencies](../../blocks/README.md)

## Reproduce

Run this command from this directory using Python 3.10 or newer. It reads the fixed integer coefficients and compressed cone witnesses, reconstructs the exact local inequalities, and checks the potential minimum and row constants. An analytic comparison extends the first-moment bound slightly below $37/200$ and also gives almost-sure divergence of fractional moments. [Thresholds and proof](../fractional-moments.md)

```sh
python3 verify.py p0185
```

The smaller certificate in `p019` verifies $p\ge19/100$ in 21,860 leaves. It gives row seed 200,000,000, row upper coefficient 266,942,108, and minimum normalized potential 14,653,628 on 8,376 rays. Run `python3 verify.py p019` to reproduce it. [Smaller certificate](p019/certificate.json)
