# The cost of weighted guessing

A guess of integer $p$ costs $p$ and tells the player whether the hidden integer is smaller, equal or larger. Once at most one candidate remains, no guess is needed. Write $C(a,b)$ for the minimum worst-case total cost on the integer interval $[a,b]$. The question asks about the growth of this cost, optimal pivots, and the effect of removing the left endpoint. [MathOverflow 80267](https://mathoverflow.net/questions/80267) · [Project Euler 328](https://projecteuler.net/problem=328)

For all $n\ge16$,

$$
\left|\frac{C(1,n)}{n}-\left(\log_2 n-\log_2\log_2 n\right)\right|\le3.
$$

Thus the second term in the cost is $-n\log_2\log_2 n$, up to an additive error of order $n$. The proof gives a search strategy for the upper bound and applies the lower bound to every valid decision tree.

## Upper and lower bounds with integer parameters

A balanced search tree of height $h$ can handle $2^{h+1}-1$ candidates. At height zero a leaf handles one candidate. At the next height the pivot handles one, and each of the two subtrees handles the previous height's capacity. If the largest candidate is $b$, such a tree costs at most $hb$.

Fix $h\ge1$, put $D=2^h$, and suppose $n\le hD$. There is a strategy costing at most $hn$. For $n<D$, use balanced search. Otherwise guess $p=n+1-D$. The upper subtree has $D-1$ candidates and needs at most $h-1$ more guesses, so this branch costs at most $p+(h-1)n\le hn$. The lower subtree has upper endpoint $n-D$, so by induction on the endpoint its cost including the first guess is at most $p+h(n-D)\le hn$. The last inequality uses $p\le n\le hD$.

For the lower bound, retain any $2^h$ consecutive possible answers with smallest answer $x$. There is a path costing at least $hx$. A guess outside the retained interval sends every retained answer to one child. A guess inside costs at least $x$ and leaves one side containing at least $2^{h-1}$ of those answers. Applying this argument inside the selected subtree proves the claim by induction. In particular, when $D\le n\le hD$, the last $D$ candidates give

$$
h(n+1-D)\le C(1,n)\le hn.
$$

## Removing the integer parameter

Choose the smallest $h$ with $n\le h2^h$. For $n\ge16$ we have $h\ge3$ and $(h-1)D/2<n\le hD$. Hence $D\le n$ and $hD\le3n$. Put $T=\log_2 n$. Taking logs gives $h\le T\le h+\log_2 h\le2h$. Consequently $D/8\le n/T\le D$. For the lower inequality one can use $DT\le2hD\le6n$. Taking another logarithm gives $h-3\le T-\log_2 T\le h$. The integer bounds also put $C(1,n)/n$ between $h-3$ and $h$, proving the estimate.

## Deleting the left endpoint

For $1\le a\le b$ one has

$$
0\le C(a,b)-C(a+1,b)\le a.
$$

Prune an optimal tree to the smaller interval, discarding a guess when all surviving answers go to one of its children. This proves the first inequality. For the second, guess $a$ first and then use an optimal tree on $[a+1,b]$.

The upper bound is attained for every $a\ge1$. On $[a,a+3]$ the cost is $2a+2$, and the set of optimal first guesses is exactly $\{a,a+2\}$. Either of those pivots works by asking the other if necessary. Pivot $a+1$ leaves the last two answers on one side and pivot $a+3$ leaves the first three, giving a strictly larger worst-case cost in either case. On $[a+1,a+3]$ the cost is $a+2$. This gives tied pivots throughout a family of intervals. The frequency of ties and the positions of pivot drops for $[1,n]$ remain open here.

[WeightedSearch.lean](WeightedSearch.lean) checks the finite-interval bounds, the explicit logarithmic estimate, the two deletion inequalities, and the complete four-answer classification against the registry's strategy and cost definitions. The proofs use only the standard Lean axioms. [Registry definitions](https://github.com/lefttosolve2/open-math-agents/blob/f42c3706496c0c2102a87ee4d8f6745fbf3ac20d/statements/mo-80267.lean)
