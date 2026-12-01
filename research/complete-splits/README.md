# Prescribed totals for indivisible weights

Given sorted nonnegative integer weights $w_0,\ldots,w_{n-1}$, let $S_i$ be the sum of the weights before $i$. There are $k+1$ labeled bins. Every vector of nonnegative integer targets totaling $S_n$ can be filled exactly if and only if

$$
k\max(w_i-1,0)\le S_i \qquad(0\le i<n).
$$

The items may include repeated weights and zeros. For two bins, this recovers the familiar condition that every integer from zero to the total is a subset sum. [Original balancing question](https://mathoverflow.net/questions/375920)

## Why the criterion works

Fill bins from the last item backwards. If all remaining capacities were smaller than the current positive weight $w_i$, their total would be at most $(k+1)(w_i-1)$. But the required total is $S_i+w_i$, which is strictly larger by the criterion. Put $w_i$ in any bin that fits it, subtract it from that capacity, and continue. This direction works for any listing satisfying the inequalities.

If an inequality fails, distribute $S_i+1$ units across $k$ small bins, giving each at most $w_i-1$. This is possible because their combined capacity is at least $S_i+1$. Give the last bin the remaining $S_n-S_i-1$ units. Every item from position $i$ onwards is too large for any small bin. The preceding items weigh only $S_i$ in total. The constructed targets therefore cannot be filled.

## Equal halves with two unrestricted large weights

Suppose just the prefix satisfies the two-bin criterion. Write $S$ for its total and append arbitrary positive weights $a\le b$. Then an equal partition exists exactly when $S+a+b$ is even and $b\le S+a$. In particular, the two largest items can both violate the usual subset-sum coverage condition on the full list.

Indeed, with $t=(S+a+b)/2$, those two necessary conditions imply $0\le t-a\le S$. Select prefix items totaling $t-a$ and put them alongside $a$. The other bin then has total $t$ and contains $b$. For example, the prefix $(1,2)$ followed by $(10,11)$ splits as $10+2=11+1$.

## The exact number of extra unit weights

For positive sorted weights, the smallest number of extra ones that guarantees every prescribed split among $k+1$ bins is

$$
\max\left(\{0\}\cup\{k(w_i-1)-S_i:0\le i<n\}\right).
$$

The added ones impose no constraint on themselves and increase the available prefix sum at each original item by exactly their count. This formula and the equal-partition test both take one scan of a sorted list.

[CompleteSplits.lean](CompleteSplits.lean) proves the equivalence, constructs the coloring of the item indices into bins, and verifies both corollaries.
