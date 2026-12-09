# A first reversal under the 49/400 floor requires an odd factor above \(10^{15}\)

Suppose Minkowski’s question-mark function has more than five fixed points on the unit interval. Then at least one of the following holds.

* There is a reduced \(p/q\) in \((5/12,3/7)\) with \(q>2^{18,293,230}\) and \(q^2|?(p/q)-p/q|<49/400\).
* There is a first reversal satisfying the prefix inequalities in the previous certificate. Its anchor has denominator \(2^t r\) with \(r\) odd and \(r>1,000,000,000,000,000\).

Lean proves the alternative by exhausting the arithmetically possible pairs \((r,e)\) up to the displayed limit. The general five-fixed-point problem remains open. [Formal alternative](QuadrillionPhaseAudit.lean) · [First-reversal constraints and prefix inequality](ContinuantReturn.md)

For each candidate, let \(c=(r-e)/2\) and start the two continuants at \(A=B=1\). The next bit is \(c\bmod 2\). Replace \(c\) by \((c+(c\bmod2)r)/2\), then add \(A\) to \(B\) for bit one or \(B\) to \(A\) for bit zero. After \(n\) steps a hypothetical reversal requires \(49B^2+400AB<50+504\cdot2^{n+1}\). Lean checks the two selected depths 128 and 352. An independent bit-by-bit replay finds that all 168,447 candidate pairs have already violated the inequality by depth 306. [Sieve theorem](QuadrillionPhase.lean) · [Independent replay](verify_quadrillion_phase.py)

To check 352 levels economically, the kernel verifies every byte-sized transition against eight ordinary steps, then uses the common 64-bit prefix when the congruence permits it. The exact input columns after that prefix are 6,174,491,405 and 2,183,012,371. The replay separately checks all 32,768 combinations of an odd modulus residue and a phase residue modulo 256. [Byte equivalence](PackedPhaseBytes.lean) · [Prefix and candidate equivalence](QuickPhaseSieve.lean)
