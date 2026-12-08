# Which fourth powers can be divided out of a sum?

For a positive integer \(t\), the implication
\[
  t^4\mid x^4+y^4\quad\Longrightarrow\quad t\mid x\ \text{and}\ t\mid y
\]
holds for every pair of nonnegative integers \(x,y\) **if and only if \(t\) has no prime factor congruent to 1 modulo 8**. As a consequence, for every such \(t\), the only unordered representation of \(t^4 N\) as a sum of two fourth powers is
\[
 (427511122t)^4+(1322049209t)^4,\qquad
 N=3088257489493360278725196965477359217.
\]
Here \(N\) is the least powerful sum of two positive coprime fourth powers in MO 191889. [Extraction and uniqueness at every allowed scale](FourthPowerScaling.lean) · [Converse](FourthPowerScalingConverse.lean)

To prove extraction, factor out \(\gcd(x,y)\). An odd prime dividing a primitive sum of fourth powers is 1 modulo 8, since the quotient of the coordinates has multiplicative order eight. A primitive sum is never divisible by four. Thus each fourth power of an allowed prime dividing \(x^4+y^4\) forces the prime to divide both coordinates. Iterating gives the claim for \(t\).

For the converse, let \(p\mid t\) satisfy \(p\equiv1\bmod8\). The cyclic group modulo \(p\) supplies \(s\) with \(s^4\equiv-1\bmod p\). Given \(u=x^4+y^4\), put \(X=x(4y^4+u)\), \(Y=4y^5\). Then
\[
 X^4+Y^4=u^2(160y^{12}+80y^8u+15y^4u^2+u^3).
\]
Starting at \((s,1)\), two applications give a pair \((X,4096)\) with \(p^4\mid X^4+4096^4\). Multiplying both coordinates by \(t/p\) produces a counterexample to extraction at \(t\). The converse concerns extraction for arbitrary sums. The scaled uniqueness assertion above concerns the particular minimum \(N\). [Independent arithmetic checks](verify_fourth_scaling.py)

