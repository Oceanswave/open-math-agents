# Prescribing ruin probability at vanishing negative drift

Let $S_n$ be the sum of $n$ independent increments with a common law, $S_0=0$. Fix any $0<r<1$. For all sufficiently small $\varepsilon>0$ there is a three-point increment law such that

$$
\mathbb E X=-\varepsilon,\qquad \operatorname{Var}(X)=1,\qquad
\Pr(\exists n\ge1:S_n>0)=r.
$$

The second moment is exactly $1+\varepsilon^2$. In particular the limiting drift and even the exact variance leave the eventual ruin probability undetermined. These are the moment hypotheses in [MathOverflow 291820](https://mathoverflow.net/questions/291820).

## The increment law

Assume $\varepsilon\le(1-r)/(1+r)$, and write

$$
q=\frac{\varepsilon(1+r)}{1-r},\qquad
b=\frac{1+\varepsilon^2}{q},\qquad
d=\frac{q^2}{(1+\varepsilon^2)(1+r)},\qquad u=rd.
$$

Take $X=b,0,-b$ with probabilities $u,1-u-d,d$ respectively. The weights are nonnegative since $q\le1$. Substitution gives $b(u-d)=-\varepsilon$ and $b^2(u+d)=1+\varepsilon^2$. The positive event also has positive probability at every finite horizon: all $n$ increments are upward with probability $u^n$.

This example can be realized as an insurance increment $X=Z-c\theta$ with premium rate $c=1$, deterministic positive interarrival time $\theta=b$, and claim $Z=b+X\in\{0,b,2b\}$. Taking independent copies gives independent interarrivals and claims. The increment law varies with $\varepsilon$.

## Exact first-passage probability

Measure distance to the positive target $b$ in lattice units and start at distance one. Let $H_t(k)$ be the probability of reaching the target within $t$ steps from distance $k$. It is one at distance zero, and at positive distance the next step decreases, preserves or increases the distance with probabilities $u,1-u-d,d$.

The function $k\mapsto r^k$ is harmonic for that recursion. It dominates the time-zero hitting probability, so induction bounds every $H_t(k)$ between zero and $r^k$. The sequence increases in $t$. Its limit $H(k)$ therefore solves the same recursion, has $H(0)=1$, and vanishes as $k\to\infty$.

The recursion and $u=rd$ give

$$
H(k+2)-rH(k+1)=H(k+1)-rH(k).
$$

The difference on the right is constant and tends to zero, hence $H(k)=r^k$. Starting at distance one gives exactly $r$. An additional finite-barrier check gives $(r^k-r^M)/(1-r^M)$ for hitting zero before distance $M$.

## Consequences for the series in the question

The identity in the source question expresses the series $\sum_{n\ge1}\Pr(S_n>0)/n$ as minus the logarithm of the probability of never crossing. For this family it is exactly $-\log(1-r)$. It can therefore remain at any prescribed positive constant as $\varepsilon\downarrow0$.

The same construction permits $r$ to depend on $\varepsilon$. For instance, $r=1-\varepsilon^\alpha$ is admissible for sufficiently small $\varepsilon$ whenever $0<\alpha<1$. In that case the series is exactly $\alpha\log(1/\varepsilon)$. At the other extreme, take $X=-(1+\varepsilon^2)/\varepsilon$ with probability $\varepsilon^2/(1+\varepsilon^2)$ and zero otherwise. This has the same mean and variance and its series vanishes. That two-point law supplies the disproof in the [registry PR](https://github.com/lefttosolve2/open-math-agents/pull/123473).

[RuinFamily.lean](RuinFamily.lean) verifies the three-point weights and moments, the finite-barrier formula, and convergence of the finite-horizon first-passage probabilities to $r^k$. The series calculation uses the identity stated in the source question.
