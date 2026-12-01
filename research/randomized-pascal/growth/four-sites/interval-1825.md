# Divergence for sum probabilities from 73/400

Let $S_n$ be the sum of row $n$ of the randomized Pascal triangle, starting with a single 1 in row zero. For every fixed $73/400\le p\le1$ and every $n\ge0$,

$$
\mathbb E S_n\ \ge\ \frac{100{,}000{,}007}{200{,}940{,}797}
\left(\frac{10001}{10000}\right)^n .
$$

The arithmetic mean of the first $N$ rows, taken over all their entries, diverges both in expectation and almost surely. A likelihood comparison extends both conclusions to $p>(73/400)(10000/10001)^{1/4}$, approximately $0.182495437785$. A row-mass comparison improves the sufficient condition to $p>12888394348/70629888123$. [Sharper bias comparison](coupling.md) The question for all $p>0$ remains open. [Original question](https://mathoverflow.net/questions/479618) · [Likelihood comparison and fractional moments](../fractional-moments.md)

## The interval between the two certificates

Set $q=73/400$ and $h=37/200$. The new certificate covers $[q,h]$. The previous certificate covers $[h,1]$. The two potentials can differ because the coin bias is fixed throughout any one triangle. [Previous certificate and four-site proof](README.md)

For a row extended with zeros on both sides, sum the potential $P$ over all windows of four consecutive entries. Its 97 features and the antisymmetric flux $H$ have the form used in the previous proof. For a window of five parents, let $L,R$ be its left and right four-tuples and let $Y$ be the four updated entries. Writing $r=10001/10000$, the checked inequality is

$$
\mathbb E P(Y)\ge r\left(\frac{P(L)+P(R)}2+H(L)-H(R)\right).
$$

For each $j=0,\ldots,4$, use bias $h$ on a uniformly chosen $j$-subset of the four positions and bias $q$ on the others. The inequality is verified for each of these five laws. To get any $q\le p\le h$, independently choose the higher bias for each position with probability $(p-q)/(h-q)$. The resulting coins are independent with bias $p$. Conditioning on the number of higher-bias positions gives a convex combination of the five verified laws. [Integer coefficients](p01825/certificate.json)

On the cone for each ordering of the five parents, the checker expands all sixteen child outcomes. It checks 300 inequalities up to reversal by subdividing those cones and testing rational lower bounds at their generating rays. The certificate contains 404,927 certified leaves. The minimum of the normalized potential on nonnegative four-tuples of sum one is $28{,}628{,}155/2$, obtained by checking 21,615 distinct rays of the arrangement of feature and coordinate planes. [Cone witnesses](p01825/cones.json.gz) · [Standard-library verifier](verify.py)

Summing the local inequalities cancels the flux. The initial row potential is $200{,}000{,}014$, and the triangle inequality bounds the row potential above by $401{,}881{,}594\,S_n$. This gives the displayed bound on $[q,h]$. On $[h,1]$ the earlier bound has a larger prefactor and the same rate. For the almost-sure assertion, a bounded subsequence of prefix means would give a stationary limiting window law with finite coordinate means and positive mean mass. The positive lower bound on $P$ then contradicts the local growth inequality after integration. At $p=1$ the row sum is deterministically $2^n$. [Stationary-law argument](../sample-paths.md) · [Positive mean from residues](../../blocks/README.md)

From this directory, reproduce the interval certificate with Python 3.10 or newer.

~~~sh
python3 verify.py p01825
~~~
