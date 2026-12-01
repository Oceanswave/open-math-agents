# Comparing nearby biases by the change in row mass

For every fixed $p>1737590360661/9654471777361\approx0.179977776178$, the ordinary arithmetic mean in the randomized Pascal triangle diverges almost surely and in expectation. The expected row sums grow exponentially. The improvement below $q=9/50$ follows by charging a change of bias to the total mass lost when a sum is replaced by an absolute difference. [Certified interval from $q$](interval-180.md) · [Original problem](https://mathoverflow.net/questions/479618)

## The comparison for an arbitrary finite row

Let $S$ be the sum of a fixed row extended by zeros. Let $\Phi$ be the sum over all consecutive four-site windows of a continuous, piecewise linear potential $P$. Suppose $M S\le\Phi\le U S$ for every row and $\mathbb E_q\Phi'\ge r\Phi$ after the next generation at bias $q$, where $1<r<2$ and the prime denotes the child row. Suppose increasing coordinate $i$ of a window by $d\ge0$ increases $P$ by at most $L_i d$. Put $L=\sum_i L_i$.

Couple the coins at $p\le q$ using one independent uniform random variable for each child, with a head when that variable is below the given bias. When a coin changes, its child increases by $2\min(a,b)$ for parents $a,b$. Change one coin at a time inside each four-site window and sum the one-sided bounds. A child occurs once in each position of the window, so

$$
\mathbb E_q\Phi'-\mathbb E_p\Phi'\le 2(q-p)L\sum_j\min(a_j,a_{j+1}).
$$

The expected ordinary row mass satisfies the exact identity $\mathbb E_p S'=2S-2(1-p)\sum_j\min(a_j,a_{j+1})$. Set $A=(q-p)L/(1-p)$ and $\Psi=\Phi-AS$. Substitution gives
$$
\mathbb E_p\Psi'\ge r\Phi-2AS\ge B\Psi,\qquad B=\frac{rM-2A}{M-A}.
$$
The last inequality uses $\Phi\ge MS$, $r\le2$ and $0\le A<M$. In particular $B>1$ whenever $A<M(r-1)$. From the single unit seed, $\mathbb E_p S_n\ge [(\Phi_0-A)/(U-A)] B^n$. This proves divergence of the expected prefix mean.

For the almost-sure assertion, a bounded subsequence of empirical prefix means would give a stationary window law of finite positive coordinate mean $m$. Under this law $\mathbb E\min(a,b)=m/[2(1-p)]$ by the same child mass identity. Let $V$ be the expected four-window potential. The local inequality at $q$ gives an expected child potential at least $rV$ because the expected flux difference vanishes by stationarity of the parent windows. Changing the four coins from $p$ to $q$ increases the expected potential by at most $Am$. But at $p$ the child has expected potential $V$. Thus $(r-1)V\le Am$, whereas $V\ge Mm$. Here the lower bound follows from the pointwise window bound $P(x)\ge(M/4)\sum x_i$. This contradicts $A<M(r-1)$. [Stationary window argument](../sample-paths.md) · [Positive mean from residues](../../blocks/README.md)

## Exact constants

For the $q=9/50$ certificate the four slopes are $44{,}856{,}280$, $56{,}772{,}493$, $56{,}772{,}493$ and $44{,}856{,}280$. Here $L=203{,}257{,}546$, $M=1{,}046{,}630{,}556/19$, $U=312{,}461{,}698$ and $\Phi_0=199{,}999{,}970$. Substitution with $r=10001/10000$ gives the threshold above. [Interval certificate](interval-180.md)

For the $q=73/400$ certificate, $M=57{,}256{,}310$, $U=401{,}881{,}594$, $\Phi_0=200{,}000{,}014$ and $r=10001/10000$. The four one-sided coordinate slopes are $46{,}222{,}650$, $59{,}725{,}045$, $59{,}725{,}045$ and $46{,}222{,}650$. Their sum is $211{,}895{,}390$. Solving $A<M(r-1)$ gives the earlier threshold $12888394348/70629888123$. Above $q$ the existing interval certificates apply. [Potential coefficients](p01825/certificate.json) · [Original certificate and row bounds](interval-1825.md)

The slope checker combines identical absolute forms, then maximizes each coordinate of the linear gradient on the chambers where the forms have fixed signs. Coordinate planes make the chambers pointed. Every full-dimensional chamber contains an extreme ray in its closure, obtained by intersecting independent planes of codimension one less than the dimension of the ambient space. Forms nonzero on that ray already have their signs fixed. For forms that vanish, perturb the ray infinitesimally. Subtracting a multiple of the ray from the perturbation sets one coordinate to zero without changing any unresolved sign. The remaining calculation has one fewer dimension. Positions required to be nonnegative remain constrained only where the ray has coordinate zero. Adding coordinate planes at each stage covers every possible choice of signs. A branch is discarded only when assigning every remaining form its individually most favorable sign cannot improve any of the four computed maxima. Continuity extends the slope bounds to segments contained in chamber faces.

Run `python3 coupling.py p018` or `python3 coupling.py p01825` in this directory. Python checks the slope and mass constants with integers and rational arithmetic. Lean verifies the finite Bernoulli comparison, the corrected growth recurrence and the rational threshold calculation. [Slope checker](coupling.py) · [Lean transfer lemmas](../lean/PascalBiasCoupling.lean)
