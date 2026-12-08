# A reversed Farey edge forces rational displacement below one eighth

Write \(F\) for Minkowski's question-mark function. A reversed edge is a pair of adjacent vertices in the lower seed \((5/12,3/7)\) at which \(F(x)-x\) goes from strictly positive to strictly negative. If one exists, there are coprime integers \(p,q\) such that
\[
  5/12<p/q<3/7,\qquad q>2^{5,716,233},\qquad
  q^2\,|F(p/q)-p/q|<1/8.
\]
This implication is unconditional. Combining it with the earlier exclusion of fixed contacts would prove that there are exactly five fixed points if all reduced fractions in the stated range have normalized displacement at least \(1/8\). Establishing this last inequality for unbounded denominators remains open. [Lean theorem and conditional count](EighthRationalWitness.lean) · [Fixed contacts](NoFixedContact.md)

## One test for each new vertex

A new vertex \(p/q\) has odd index \(i\) in its first Farey row \(N\). Its matched value is \(i/2^N\). Put \(\delta=|i/2^N-p/q|\), and use the immediate neighbor on the right for positive displacement or on the left for negative displacement. Write \(d\) for this neighbor's denominator. After \(t\) subdivisions that retain the original vertex, the separation of the two Farey vertices is \(1/[q(d+tq)]\). Their dyadic separation is \(1/2^{N+t}\). The resulting edge reverses exactly when
\[
 \delta<\Delta(t),\qquad \Delta(t)=\frac1{q(d+tq)}-\frac1{2^{N+t}}.
\]

Let \(P\) be the least \(t\ge2\) with \((d+tq)(d+(t+1)q)\le2^{N+t+1}\). This holds by \(t=4\lfloor\log_2 q\rfloor+40\). The inequality is equivalent to \(\Delta(t+1)\le\Delta(t)\); once true at \(t\ge2\), it stays true. At the two early indices, an increase at zero forces an increase at one. Thus every \(\Delta(t)\) is bounded by the larger of \(\Delta(0)\) and \(\Delta(P)\). If any reversed edge exists, take its first row and trace its even-index endpoint back to birth. That birth edge could not already have reversed. It follows that some new vertex in the seed satisfies \(\delta<\Delta(P)\). Conversely, this strict inequality exhibits a reversed edge. [Envelope](BirthFanPeak.lean) · [Equivalence](SingleBirthFanTest.lean)

## The normalized inequalities

Suppose all vertices in the closed seed have normalized displacement at least \(1/8\). Orient the older endpoint of a first reversal so its signed displacement is positive. Let \(u+1\) count the subdivisions from birth up to the first reversal. Write
\[
 \theta=d/q,\quad r=\theta+u,\quad z=q^2\delta,\quad H=q^2/2^{N+u}.
\]
Here \(0<\theta<1\), \(z\ge1/8\), and \(H>0\). The new neighbor has negative oriented displacement. Each earlier neighbor has positive oriented displacement. Applying the assumed floor at these vertices gives
\[
 z+H/2\le \frac1{r+1}-\frac1{8(r+1)^2},\qquad
 z+2^j H\ge \frac1{r-j}+\frac1{8(r-j)^2}\quad(0\le j\le u).
\]
The opposite neighbor at birth has denominator \(q-d\), giving the additional requirement
\[
 \left|(1-\theta)+(1-\theta)^2(z-2^u H)\right|\ge1/8.
\]
[Signed fan coordinates](BirthFanScale.lean) · [Extraction at the first reversal](FirstFanFloor.lean)

To eliminate \(H,z\), put \(A=2^{j+1}, R=r+1,D=r-j\). Multiplying the first inequality by \(A\), using the second and \(z\ge1/8\), and clearing positive denominators gives
\[
 (A-1)R^2D^2+A D^2+R^2-8(ARD^2-DR^2)\le0 .
\]
For \(j=0\) this polynomial is strictly positive on \([0,2]\) and \([47/10,\infty)\). For \(j=2,3,4\) it is respectively positive on \([2,3]\), \([3,27/7]\), and \([4,47/10]\). Each applicable index satisfies \(j\le u=\lfloor r\rfloor\). The proof gives a positive-coefficient polynomial in the distances from the endpoints of each finite interval, and in \(r-47/10\) on the remaining ray. Only \(u=3,\ 27/7<r<4\) survives. Now \(s=1-\theta=4-r<1/7\). The inequalities for the new vertex and the \(j=3\) ancestor imply \(|s+s^2(z-8H)|<1/8\), contradicting the opposite neighbor's floor. [Polynomial certificates](FirstReversalPolynomials.lean) · [Final inequalities](EighthFanObstruction.lean) · [Combined contradiction](EighthFanAlgebra.lean)

The two seed endpoints have normalized displacements \(3/2\) and \(7/16\). The only interior reduced fraction with \(q\le19\) is \(8/19\), with normalized displacement \(19/64\). The previously verified separation for \(19<q\le2^{5,716,233}\) excludes the rest of the finite denominator range. Every remaining witness is interior and has the claimed denominator. The archive also contains the project-format reduction and both discharged supporting steps. [Finite bound](RationalGapExponent5716233.lean) · [Project verdicts](project-eighth-witness) · [Axiom audit](EighthReversalAudit.lean)

