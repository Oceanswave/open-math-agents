# An exact local displacement formula and an obstruction at every earlier row

Let $F$ be Minkowski’s question-mark function. If an additional fixed point exists, there is a reduced fraction $x=p/q$ in $(5/12,3/7)$ with $q>2^{18293230}$ and $q^2|F(x)-x|<242/1967$. Its dyadic image $y=F(x)=j/2^n$ in lowest terms also lies in the seed and satisfies

$$n>22865466,\qquad 2^n|F(y)-y|<F(242/1967)=261057/33554432.$$

The kernel checks both inequalities for the same fraction and its image. [Dyadic witness](CalibratedDyadicReturn.lean)

There is an exact formula behind the bound. At the birth row $n$ of $x=p/q$, choose a real point $z$ with $t=q^2|z-x|\le1$. Let $d$ be the denominator of the neighbor on that side of $x$. Then

$$2^n|F(z)-F(x)|=F\!\left(\frac{t}{1+t(1-d/q)}\right).$$

To see this, give the center homogeneous weight $1-td/q$ and its neighbor weight $t$. Their weighted fraction is exactly $z$ by the unit Farey determinant. The conjugacy of the Farey cell and the dyadic interval gives the formula on both sides. The correction decreases the argument because $d\le q$. [Endpoint formula](EndpointDisplacementLaw.lean)

Suppose now that the scaled displacements of **all** relevant Farey vertices in the seed are at least $49/400$ and a reversed edge exists. At the first reversal let $b$ be the available history depth, and read the low bits of its oriented parent index. Start at $(A,B)=(1,1)$. At a one bit replace $B$ by $A+B$. At a zero bit replace $A$ by $A+B$. For every prefix of length $n\le b$, the resulting integers must satisfy

$$49B^2+400AB<50+504\cdot 2^{n+1}.$$

The evolving positive endpoint lengths $\ell,r$ satisfy $A\ell+Br=1$. The signed displacement bound on the right endpoint gives $c\le r^2(z+JM)-Ar$, with $c=49/400$, $z<1/8$, $M<63/50$, and $0\le J<2^{n+1}$. Because $Br<1$, this implies $cB^2+AB<z+JM$. [Length and determinant identities](AncestorContinuantBudget.lean) · [Recovery of the actual parent-index bits](IndexContinuantBudget.lean)

Write the anchor denominator as $2^t r$ with $r$ odd, and write the reversal depth as $2t+k$. Once the signed residual $e$ is known, these bits can be computed from $c_0=(r-e)/2$ by $c_{i+1}=(c_i+(c_i\bmod 2)r)/2$. If a length-$p$ block returns to the same phase and its two weights from $(1,1)$ have minimum $g$ with $g^2>2^p$, then either $b<p(2\cdot 2^p)$ or $t+k\le p(2\cdot 2^p)$. This gives a finite depth test for every such period. [Integer phase and its bound](IntegerPhaseBudget.lean) · [Periodic growth proof](GrowingPhasePeriods.lean)

The earlier 67-bit congruence and the integer mass and displacement bounds leave **1,347** pairs $(r,e)$ with $r\le 10^{14}$. Every pair violates the continuant inequality by bit 215 in the independent computation. Lean separately checks the complete lattice-parameter ranges and rules out every candidate using cutoffs 128 and 352. Thus either a rational with scaled displacement below $49/400$ exists beyond the checked denominator range, or the odd part of the first reversal’s anchor denominator exceeds **100,000,000,000,000**. The five-fixed-point conjecture remains open. [Kernel certificate](HundredTrillionPhase.lean) · [Combined alternative](ContinuantReturnAudit.lean) · [Exact replay, including 10,230 local formula checks](verify_continuant_return.py)
