# A uniform bound for the change in the Farey log determinant

At every stage of the trace-selected sequence, let \(m,n\) denote the lengths of the expanding and contracting parent words. For a word with length \(l\), trace \(t\) and larger eigenvalue \(A=(t+\sqrt{t^2-4})/2\), write \(e_l=\log A-(l/2)\log 2\). The two parent rates have signs \(e_m>0>e_n\). Lean proves that the quantity \(D=n e_m-m e_n\) satisfies, at every stage,
\[
  |D-D_0|\le \frac{9}{128}-\frac{12(m+n+1)}{2^{m+n}},\qquad D>\frac15 .
\]
Here \(D_0=6\log((6+\sqrt{32})/2)-5\log((7+\sqrt{45})/2)\). These inequalities give uniform positive lower and finite upper bounds for the combined parent rates, independent of the number and direction of the trace updates. [Determinant bound](TraceDriftBudget.lean)

For the two parent eigenvalues \(A,B\) and the mediant eigenvalue \(E\), the trace identity gives \(AB<E\) and \(E^2<(AB)^2+6\). The expanding parent satisfies \(A^2>2^m\), and the contracting parent satisfies \(2^{n-1}<B^2<2^n\). Consequently the correction to additivity obeys \(0<e_{m+n}-e_m-e_n<6/2^{m+n}\). One mutation changes \(D\) in absolute value by at most \(6L/2^L\) for \(L=m+n\). Summing this estimate along strictly increasing lengths gives the stated bound. [Root estimates](FareyLogCorrection.lean) · [Energy induction](TraceEnergyBounds.lean) · [One-step identities](TraceLogDeterminant.lean)

The independent integer check encloses all three eigenvalues by dyadic rationals at 19 successive stages through length 6,510. At the first 14 stages it also verifies rational upper and lower bounds for \(\exp(D-D_0)\). This result controls the rate drift used in the argument about binary factor cutoffs. A bound for those cutoffs strong enough to rule out a fixed local extremum remains a separate step. [Integer verifier](verify_trace_drift_budget.py)

