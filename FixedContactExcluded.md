# Every lower fixed point has both displacement signs in every neighborhood

Let F be Minkowski's question-mark function. If 0<x<1/2 and F(x)=x, every neighborhood of x contains y with F(y)>y and z with F(z)<z. This proves the contact-exclusion subproblem OEIS A048820.R1.H3.R17.H2. The Lean theorem has the exact project proposition as its type. [Contact exclusion and audit](FixedContactExcluded.lean)

**Exactly five fixed points exist if and only if there is no reversed adjacent Farey edge in the seed.** For row n, let a/b and c/d be consecutive Stern–Brocot vertices, at indices i and i+1, strictly inside (5/12,3/7). The two inequalities defining a reversal are

$$
2^n a<i b,\qquad (i+1)d<2^n c.
$$

A single such edge forces at least nine fixed points. Let rₙ be the number of these edges at row n. For every nonnegative integer K, the fixed set is finite of size at most 4K+5 exactly when rₙ≤K for every n≥5. If finite, its size equals 4rₙ+5 on every sufficiently late row. In particular seven fixed points are impossible. The existence of even one reversed edge remains open. [Integer equivalence and unconditional census](FixedContactExcluded.lean) · [Counting sign changes](ExactReversalCensus.lean)

## Proof of contact exclusion

Assume the displacement has a local maximum at an interior nondyadic fixed point. The rounded digit counts at each trace-selected length L hold on a tail starting at some T≤K(3L)⁶⁴. Bad approximation and repetitions in the rotation word impose the reverse restriction L≤400(T+C+3) on every valid cutoff. All constants here may depend on the fixed point. [Polynomial upper bound](SelectedStageCutoffs.lean) · [Necessary lower bound](TransientContactFactors.lean)

At the birth of a mediant of length b, suppose the absolute logarithmic rate is less than b⁻⁷⁰. The other parent has length a≤b. The determinant lower bound 1/5, together with the bounded change of each rate under mutation, forces the next b⁶⁷+1 choices to retain the tiny-rate parent. Throughout this run the other rate stays above 1/(10b). Its length increases by b at each step. [Persistence under mutation](TraceRunPersistence.lean) · [Initial determinant and run margin](TraceBirthData.lean)

Past the first step the available matching context is at least b. For sufficiently large b, one can choose j with g=6(j+1)+1≤b/1000 and 2/4ʲ<1/(10b). Each of the following b⁶⁷ cutoff increments costs at most g digits. Their total length gain is b⁶⁸, while the initial cutoff is at most K(12b)⁶⁴ plus a fixed start index. This contradicts the necessary lower bound. Consequently every sufficiently large newborn rate has magnitude at least b⁻⁷⁰. [Run contradiction](LongRunCutoff.lean) · [Constants and exponential estimate](CutoffScaleEstimates.lean)

Both parent lengths tend to infinity. The new rate bound then holds for each parent. If a is the shorter length, the upper determinant bound shows that L≤D·a⁷⁰ for a constant D. The new mediant rate is therefore at least 1/(D⁷⁰a⁴⁹⁰⁰). Exponential decay again provides a context g≤a/1000 that passes the two-swap test. Every sufficiently late step thus pays at most one thousandth of its length gain. Iteration gives 1000T≤L+constant, contradicting L≤400(T+C+3) as L increases. Reflection converts a lower fixed local minimum to an interior fixed local maximum. [Parent-length comparison](GrowingTraceParents.lean) · [Final contradiction](SublinearContactCutoffs.lean) · [Reflection](InteriorPeakData.lean)

The auxiliary integer program independently checks the seed signs and sign-change identities along 16,383 edges and 135 rational cases of the long-run estimate. The universal conclusions use Lean proofs. [Verifier](verify_fixed_contact_census.py)

