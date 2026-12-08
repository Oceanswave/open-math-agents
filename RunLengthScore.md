# A denominator bound using each binary run length

If a binary prefix has run lengths $r_1,\ldots,r_j$ and larger Stern–Brocot denominator $Q$, then
$$Q\ \ge\ \prod_{i=1}^{j}g(r_i),\qquad
g(1)=\rho^2,\quad g(2)=\rho^4,\quad
g(r)=\frac{r+\sqrt3}{\rho^2}\quad(r\ge3),\qquad
\rho=(2+\sqrt3)^{1/6}.$$
This keeps the extra growth from every long run. For the previously certified two-piece linear functional, the one-step bound for each $r\ge3$ is attained when the two starting denominators are equal. [Product bound and equality](RunLengthContinuant.lean)

To test this with integers, assign each run a weight $w(r)$ from the supplied 64-entry table, using the final entry for $r\ge64$. Lean checks $2^{w(r)}\le g(r)^{128}$ for every positive $r$. In particular $w(1)=81$, $w(2)=162$, $w(3)=205$, and $w(4)=241$. Define the excess of a binary prefix of length $n$ to be $\sum_iw(r_i)-64n$. [Integer weights and universal proof](RunLengthGrid.lean)

Two distinct fixed points in $(0,1/2)$ force a fixed point between them whose prefix excess stays bounded above at every depth. Thus unbounded prefix excess at every fixed point in $(5/12,3/7)$ would settle the five-fixed-point conjecture. That unboundedness remains open. [Fixed-point witness and sufficiency theorem](LengthScoreCriterion.lean)

On the shared prefix of **2,286,455,625** bits, the excess was positive at every nonempty prefix. There are **1,143,230,545** binary runs. The longest has 31 bits. At the final bit the excess is **13,777,210,589** in units of $1/128$ of a base-two logarithm. Consequently every binary word with these runs has $Q^2/2^n\ge2^{13777210589/64}$. This finite calculation places no upper bound on the constant allowed at a hypothetical fixed point. The optional full scan takes the same ASCII prefix as the earlier verification. [Statistics](run-length-prefix.tsv) · [Independent verifier](verify_run_length_score.py)

