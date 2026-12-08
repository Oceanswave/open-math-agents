# Class-number tests for the remaining even areas

The earlier all-height descent left 87 primes and five semiprimes in an auxiliary step of MO 191889. For each of the 87 primes $p$, Lean computed the numbers of primitive reduced positive definite binary quadratic forms with discriminants $-4p$ and $-8p$. These are the fundamental discriminants of the respective quadratic fields. The representation theorem in this archive characterizes every enumerated form by its coefficients, including the sign convention on the boundary of the reduction domain. The finite count takes a set of representatives, so duplicates cannot change it. [Formal definition and membership theorem](ReducedClassFormCounts.lean) · [The 87 pairs](qin-class-pairs.json)

**64 of the 87 pairs differ modulo 16.** For example, $p=241$ gives 12 and 20. Qin’s unconditional theorem implies that $2p$ is noncongruent whenever the two class numbers differ modulo 16 and $p\equiv1\bmod16$. The project checker accepted the finite count and the reduction that isolates this theorem as H2. A formal proof of the class-number implication remains open in this branch. [Qin, *Mathematische Annalen* 383 (2022)](https://doi.org/10.1007/s00208-021-02263-x)

The other 23 primes are 1601, 3889, 4049, 4801, 5153, 5233, 5441, 5569, 5857, 6337, 6529, 7121, 7841, 8209, 8353, 8369, 8513, 8609, 8641, 9137, 9473, 9521, and 9601. The five semiprimes are 1649, 3281, 6001, 6953, and 9673. An independent computation recovers all 174 class numbers from the finite sums $-|D|^{-1}\sum_{a=1}^{|D|}a\chi_D(a)$ for the negative fundamental discriminants $D$. [Character-sum verifier](verify_qin_class_pairs.py)

## An elementary equivalence for the prime cases

For a prime $p\ge41$ congruent to 1 modulo 8, $2p$ is a congruent area exactly when one of the following equations has a solution in positive integers $r,s,z$ with $\gcd(r,s)=1$ and the indicated parity.

| Equation | Parity |
| --- | --- |
| $r^4+s^4=pz^2$ | $r+s$ odd |
| $r^4+4s^4+12r^2s^2=pz^2$ | $r$ odd |
| $r^4+4s^4-12r^2s^2=pz^2$ | $r$ odd and $s$ even |

In the forward direction the fourth possible allocation of squarefree factors descends to a smaller denominator. For the converse, the three equations give half-angle pairs with first coordinate $2r^2s^2$ in the first case and $8r^2s^2$ in the other two. Their second coordinates are respectively $r^4+s^4$, $(r^2+2s^2)^2$, and $(r^2-2s^2)^2$. [Forward proof](ThreeQuarticCovers.lean) · [Converse and equivalence](RecoverQuarticCovers.lean)

[Project reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean) · [Finite proof](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.lean) · [Proof verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3-verdict.json)

