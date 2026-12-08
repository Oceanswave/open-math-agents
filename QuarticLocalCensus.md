# Primitive quartic congruences and the four slopes at the minimum

For a positive modulus \(m\), consider primitive ordered residue pairs \((x,y)\) satisfying \(x^4+y^4=0\pmod m\). Here primitive means \(\gcd(x,y,m)=1\). The second coordinate is necessarily a unit, so \(x/y\) is defined. Each root of \(z^4=-1\) gives exactly \(\varphi(m)\) pairs, one for each choice of the second coordinate. [Lean bijection](PrimitiveQuarticPairs.lean)

The number of roots is zero if four divides \(m\) or if any odd prime divisor is outside the class 1 modulo 8. In every other case the count is \(4^s\), where \(s\) is the number of distinct odd prime divisors. This includes one root for each of the moduli 1 and 2. For odd prime powers in the split class, one root has order eight and its four odd powers exhaust the roots. The Chinese remainder equivalence multiplies the counts. [Prime powers](QuarticLocalCounts.lean) · [Chinese remainder proof](QuarticChineseCounts.lean)

There is an explicit way to lift a seed. For odd \(m\), let \(c=(3m^2+1)/4\). Given \(m\mid x^4+1\), the integer \(x(1+c(x^4+1))\) is a root modulo \(m^2\) and retains its original residue modulo \(m\). Each iteration doubles the exponent. [Precision-doubling proof](QuarticRootLifting.lean)

In the minimum for MO 191889 a square factor is \(p^2\) with \(p=338837713\). Applying one lift to 272581753 and taking the four odd powers recovers every slope in the minimum proof. The lift itself equals the ratio of 427511122 to 1322049209 modulo \(p^2\). [Checked reconstruction](QuarticMinimumDirections.lean) · [Original uniqueness proof](MinimumRepresentation.lean)

An independent integer program enumerates the roots for every modulus through 2,048 and the primitive pairs for every modulus through 96. It also checks repeated lifts and reconstructs the four slopes from their seed. [Reproduction script](verify_quartic_local_counts.py)

