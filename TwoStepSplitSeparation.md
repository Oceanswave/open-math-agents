# Two iterations through denominator exponent 11,432,464

Take a candidate for the coarsest binary midpoint between distinct lower fixed points. Write $z=(2i+1)/2^{n+1}$. If $n+1\le 11{,}432{,}464$, its orbit leaves the intersection of the seed, the binary parent and the Farey parent by the second iteration. The exponent bound applies to the reduced denominator of $z$.

The candidate assumptions place $z$ strictly between the endpoints of its Farey parent. Consequently $2^{n+1}|?(z)-z|<1$. A midpoint initially in the closed seed is in its interior because neither endpoint has a power-of-two denominator. The [previous one-step census](FiniteDyadicStepCensus.lean) then leaves only $27/64$, $431/1024$, $861/2048$, $13775/32768$ and $55099/131072$. The first exits at step two, and the others exit at step one. An initial state outside the seed already fails at step zero. [Finite classification and unconditional escape](FiniteSplitSeparation.lean) · [Two-step proof](SplitTwoStepCensus.lean) · [Five-case project verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R3.H1.R1.H1.R1.H3-verdict.json)

## A shorter formula at arbitrary depth

Let the Farey parent be $a/b<c/d$. Put $M=2^{n+1}$, $J=2i+1$, $U=Mc-Jd$ and $V=Jb-Ma$. At an interior midpoint these weights are positive. Write $s=\min(U,V)$ and $g=|V-U|$. When $g>0$, divide $s=hg+r$ with $0\le r<g$. The normalized step satisfies

$$2^h M|?(z)-z|=1-\tfrac12 ?(r/g).$$

Thus the rational evaluation on the right has denominator at most $g$. To see the identity, first use Farey conjugacy to write $M|?(z)-z|=?(g/(s+g))$. Remove $h$ left branches and use reflection on the final fraction $g/(g+r)$. In particular, if $g=1$, then the displacement is exactly $1/(M2^s)$. [Euclidean displacement proof](QuotientSplitDisplacement.lean)

If $V>U$, the image moves to the right. Staying in the Farey parent requires $d M |?(z)-z|\le U$. If $U>V$, the corresponding left-hand condition is $b M |?(z)-z|\le V$. In either case, a retained image forces the denominator of the endpoint in the direction of motion to be at most $s\,2^{\lceil s/g\rceil}$. [Directional bounds](DirectionalSplitEscape.lean) · [9,216 independent quotient checks](verify_quotient_split.py)

The project checker accepted the reduction separating the finite and unbounded ranges and the standalone five-case proof. The archive contains the Lean proof of the full bounded classification using the earlier census. Its standalone project-format certificate and the unbounded escape assertion are distinct obligations. [Reduction](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R3.H1.R1.H1.R1.lean) · [Axiom audit](TwoStepSeparationAudit.lean)

