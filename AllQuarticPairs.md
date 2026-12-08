# All solutions of the quartic congruence

At the least powerful sum of two coprime fourth powers, let \(M=17^3\cdot73993169^2\cdot338837713^2\). There are **1,603,168,940,339,324,679,731,844,613,730,604,611,649** ordered pairs of residues modulo \(M\) with \(x^4+y^4=0\pmod M\). Exactly **186,022,095,127,614,102,395,563,529,843,536,822,272** of these pairs satisfy \(\gcd(x,y,M)=1\). [Exact Lean counts](MinimumQuarticPairTotals.lean)

For a prime power \(p^e\), write \(A_e\) for the total number of ordered solutions and \(P_e\) for its primitive count. Then \(A_0=1\). For \(1\le e\le3\) one has \(A_e=P_e+p^{2(e-1)}\). For every \(e\ge4\),
\[
A_e=P_e+p^6 A_{e-4}.
\]
Here \(P_e\) is \(\varphi(p^e)\) times the number of roots of \(z^4=-1\) modulo \(p^e\). For odd primes there are four roots when \(p\equiv1\pmod8\) and zero otherwise. Modulo two there is one root, and all higher powers of two have zero. The local counts multiply over coprime factors. [Closed algorithm for every positive modulus](AllQuarticCounts.lean)

In a nonprimitive solution modulo \(p^e\), both coordinates are multiples of \(p\). After dividing them by \(p\), the modulus in the fourth-power equation falls to \(p^{e-4}\), whereas the new coordinates still range modulo \(p^{e-1}\). Each reduced solution has \(p^3\) lifts in each coordinate. The proof constructs the bijections for division and lifting and includes the zero pair. [Bijections](SingularQuarticDescent.lean) · [Recurrence](QuarticPairRecurrence.lean) · [Chinese remainder and primitive decomposition](QuarticPairDecomposition.lean)

An independent histogram of fourth-power residues gives the same number for each modulus through 2,048 and for five higher prime powers, including \(17^4\) and \(2^{16}\). [Reproduction](verify_all_quartic_pairs.py)

