# Finite certificates for a displacement maximum

Write \(f\) for Minkowski's question-mark function and consider a nondyadic fixed point where \(f(x)-x\) has a local maximum. At a sufficiently late adjacent pair of its binary digits, let \(b,d\) be the left and right Farey denominators before that pair, and put \(M=2^n\) at depth \(n\). For positive homogeneous coordinates \(u,v\) of the continuation after the pair, set
\[
 P=((2b+d)u+(b+d)v)((b+d)u+(b+2d)v),\qquad E=u^2+3uv+v^2.
\]
An actual 01 requires \(P\le4ME\), and an actual 10 requires \(P\ge4ME\). Swapping these digits changes the dyadic ordinate by exactly one fourth of the prefix scale. Reflection gives the complementary test at a local minimum. [Swap calculation](ActualPeakSwaps.lean) · [Eventual inequalities](EventualPeakSwaps.lean)

A specified finite continuation gives a nonnegative unimodular matrix. Substitute its two linear coordinate forms into \(P-4ME\) for 01, or \(4ME-P\) for 10. The resulting \(Au^2+Buv+Cv^2\) is strictly positive for every \(u,v>0\) precisely when \(A,C\ge0\) and either \(B\ge0,\ A+B+C>0\), or \(B^2<4AC\). A positive test therefore excludes the specified continuation. Conversely, if the swap inequality fails strictly at the actual infinite continuation, one of its finite prefixes passes this test. The normalized intervals shrink to the actual parameter and the signed quadratic is continuous. An equality at the parameter supplies no strict exclusion. [Exact positivity](SwapConePositivity.lean) · [Finite test](FinitePeakSwaps.lean) · [Completeness](CompleteSwapDetection.lean)

There are also prefix-only necessities. Writing \(z=v/u\), one has
\[
 5bd\le P(1,z)/E(1,z)<(b+d)(b+d+\max(b,d)).
\]
The lower bound is attained exactly at \(b=d,\ z=1\). One identity proving it is
\[
 (2+z)(1+z)(P-5bdE)
 =((2+z)(1+z)b-((1+z)^2+2z)d)^2+(1-z)^2 E d^2,
\]
where \(P,E\) are evaluated at \(1,z\). In particular, every sufficiently late 01 requires \(5bd<4M\), using \(5\nmid 4M\). Every sufficiently late 10 requires \(4M<(b+d)(b+d+\max(b,d))\). [Area estimates](SharpSwapArea.lean)

The project reduction characterizes fixedness by membership in the matching Farey cells at all depths and the maximum by inequalities at nearby rational vertices. Its remaining hypothesis asks for the palindromic factor count bounds on the tail of a badly approximable word satisfying these and the finite tests. This arithmetic implication is still open. [Integer conditions](IntegerPeakFilter.lean) · [Native reduction, two proofs and checker verdicts](project-peak-filters)

The accompanying Christoffel-word lemmas identify the two parent blocks of a mediant and give the trace recurrences starting from \(6,7,40\). Reversing a word swaps the relevant diagonal entries, which proves the equality of the two centered traces for a palindromic middle word. [Word factorization](ChristoffelWords.lean) · [Trace identities](ChristoffelTraceRules.lean)

Run `python3 verify_peak_swaps.py` to reproduce the independent checks on 1,259 Farey brackets, 257,922 signed cell tests and 3,375 additional quadratic forms. Among 128,337 strict exclusions, 44 have negative mixed coefficient.

