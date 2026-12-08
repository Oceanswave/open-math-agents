# Prime-count probabilities in arbitrary square boxes

Fix distinct primes $p\equiv1\pmod8$ and set $M=\prod p^2$. For each $H\ge1$, sample $0\le x,y<H$. The count of the chosen primes dividing $x^4+y^4$ exactly once converges in distribution to the independent Bernoulli sum with local probabilities $4(p-1)^2/p^3$.

More precisely, the limiting probability of exactly $k$ such primes is the coefficient of $t^k$ in
$$
\frac{1}{M^2}\prod_p \bigl(p^4-4p(p-1)^2+4p(p-1)^2t\bigr).
$$
The same convergence holds for each prescribed pattern of present and absent primes. [Coefficient formula and limits](QuarticPrimeBoxDistribution.lean)

For **any** predicate on pairs that is periodic in each coordinate modulo $M$, the difference between its probability on the $H\times H$ square and its complete-period probability is at most
$$
2M/H+(M/H)^2.
$$
Cover the square by complete $M\times M$ squares, including any partial boundary squares. This bounds the number of successes from above. Applying the same bound to the complementary event gives the opposite inequality. The error tends to zero for each fixed $M$. [Finite-box estimate](PeriodicQuarticBoxLaw.lean)

The independent check counts fourth-power residues in 48 single-prime boxes and directly enumerates 20 two-prime patterns in off-period boxes. It also verifies the expected exact equality on complete periods. [Reproduction script](verify_quartic_box_law.py) · [Complete-period moments](QuarticPrimeCountDistribution.md)

