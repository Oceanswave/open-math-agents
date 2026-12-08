# A dyadic displacement that would force nine fixed points

Let \(F\) be Minkowski's question-mark function. Take \(y=J/2^n\) in \((5/12,3/7)\) with \(J\) odd. Write \(F(y)=P/2^N\) in lowest terms and let \(D\) be the odd numerator of \(|F(y)-y|\) in lowest terms. If \(y\ne27/64\) and
\[
                       D\le 2^{\lfloor 2n/5\rfloor},
\]
then \(n>11{,}432{,}464\), \(F\) has a Liouville fixed point below \(1/2\), and \(F\) has at least nine distinct fixed points on \([0,1]\). In particular a second dyadic in this interval that moves by a pure inverse power of two would disprove the five-fixed-points conjecture. These implications are unconditional Lean theorems. Whether such a second dyadic exists remains open. [Numerator theorem](DyadicNumeratorWitness.lean) · [Pure displacement theorem](PurePowerDisplacement.lean)

## An exact integer test for the special case

Write \(s\) for Stern's diatomic sequence, with \(s(0)=0,\ s(1)=1,\ s(2a)=s(a),\ s(2a+1)=s(a)+s(a+1)\). Put \(M=2^n\). The displacement of \(J/M\) is a pure inverse power of two if and only if
\[
                 \big|J\,s(M-J)-(M-J)\,s(J)\big|=1.
\]
This test uses just \(J\) and its complement. The left side is one at \(J=27,M=64\), where \(F(27/64)=217/512\). For any reduced dyadic in the interval satisfying \(S=M|F(y)-y|\le1\), the left side equals \(s(D)\) exactly. [Stern recurrences](SternRankNumerators.lean) · [Two equivalences](SternDisplacement.lean)

Indeed the Farey vertex at rank \(J\) in row \(n\) has numerator \(s(J)\) and denominator \(q=s(J)+s(M-J)\). Its signed determinant with \((J,M)\) is the expression above. The absolute determinant with a finer vertex at rank distance \(D\) inside one adjacent coarse cell is \(s(D)\). This follows by adding the two coefficient vectors at every mediant, starting with \((1,0)\) and \((0,1)\). A unit determinant places \(y\) within this one-cell test since both adjacent denominators are strictly less than \(M\). The only positive odd argument with Stern value one is one. [Farey interpolation](FareyInterpolation.lean) · [Exact rank determinant](SternRankNumerators.lean)

## Why the numerator bound suffices

The image denominator satisfies \(N>n+\lfloor2n/5\rfloor\), and \(D=|P-2^{N-n}J|\). If \(D\le2^k\) and \(n+k\le N\), one adjacent cell of row \(N-k\) contains the image rank and has \(J/M\) as an ordinate endpoint. Every coefficient of its \(k\)-th refinement is at most \(\mathrm{Fib}(k+2)\). This bounds the absolute determinant \(|E|=|Jq-Mp|\) at the central Farey fraction \(p/q\) by \(\mathrm{Fib}(k+2)\). Also \(q\le\mathrm{Fib}(n+2)\). Their product is at most \(\mathrm{Fib}(n+k+3)\). The condition
\[
                        (2n+4)\mathrm{Fib}(n+k+3)<2^n
\]
therefore implies the previously proved sufficient criterion \((2n+4)q|E|<2^n\) for a lower Liouville fixed point and nine fixed points. The same budget implies \(n+k<N\) by the image-denominator bound. For \(k=\lfloor 2n/5\rfloor\), the budget holds for every \(n\ge371\). A five-level induction uses \(\mathrm{Fib}(r+7)\le30\mathrm{Fib}(r)\) in this range. More generally Binet's formula gives the budget for \(k=\lfloor cn\rfloor\) at all sufficiently large \(n\) whenever \(0\le c<\log(2)/\log((1+\sqrt5)/2)-1\). The general real-exponent asymptotic here is a written consequence of the kernel-checked integer budget. [Coefficient bound](NearRankDeterminant.lean) · [Fibonacci budget](FibonacciNumeratorBudget.lean) · [Birth certificate](QuadraticBirthWitness.lean)

The established first-return census supplies the finite exclusions. The criterion above implies \(S<1\). Only the following five reduced dyadics in the seed satisfy \(S<1\) through \(n=11{,}432{,}464\). Only the first has \(D\le2^{\lfloor 2n/5\rfloor}\). The earlier independent GMP replay extends the finite census through \(n=1{,}143{,}231{,}831\). [Formal exclusion](DyadicNumeratorGap.lean) · [First-return census and replay](DyadicFirstReturns.md)

| \(J\) | \(n\) | \(D\) |
| ---: | ---: | ---: |
| 27 | 6 | 1 |
| 431 | 10 | 65,529 |
| 861 | 11 | 257 |
| 13,775 | 15 | 131,029 |
| 55,099 | 17 | 58,720,257 |

## Direct evaluation in Farey coordinates

Let \(a/b,c/d\) be the two parents of the vertex with ordinate \(J/M\), ordered from left to right. Define \(U=Mc-Jd,\ V=Jb-Ma\). For every integer \(k\ge0\),
\[
     S<2^{-k}\quad\Longleftrightarrow\quad kU<(k+1)V\text{ and } kV<(k+1)U .
\]
Thus \(S<1\) precisely when \(U,V>0\). In that case the exact value is
\[
                    S=F\!\left(\frac{|U-V|}{\max(U,V)}\right).
\]
Both statements are kernel-checked. Starting with \((M-J,J)\), read the first \(n-1\) bits of the \(n\)-bit word for \(J\) from the left. For a zero subtract the second coordinate from the first. For a one subtract the first from the second. This yields \((U,V)\) using only integer subtraction. For example \(27/64\) gives \((3,4)\) in that order, so \(S=F(1/4)=1/8\). [Integer equivalence](BalancedBirthCoordinates.lean) · [Exact step](EuclideanBirthStep.lean) · [Independent replay on all 3,121 reduced dyadics through exponent 18](verify_displacement_numerators.py)

Any reversed edge would require \(S<1/128\) somewhere beyond the finite census. Equivalently the two positive integer coordinates would have to satisfy both \(7U<8V\) and \(7V<8U\). The project checker accepted the reduction and its proofs of the integer identity and Farey subdivision laws. The unbounded coordinate exclusion remains open. [Project submissions and verdicts](project-balanced-birth) · [Axiom audit](DyadicNumeratorAudit.lean)

