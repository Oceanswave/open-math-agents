# A stronger rational-approximation bound at the two extremal fixed points

Let \(x\) be either the smallest or the largest fixed point of Minkowski’s question-mark function in \((0,1/2)\). Write \(\varphi=(1+\sqrt5)/2\), take natural logarithms, and put
\[
K=\frac{2}{\log 2}-\frac1{\log\varphi}=0.807303160542899\ldots,\qquad
C(q)=K\log q+\frac{2}{\log 2}\log(K\log q+7)+13 .
\]
For every integer numerator \(p\) and every integer denominator \(q\ge10\), Lean proves
\[
  \left|x-\frac pq\right|\ge\frac{1}{C(q)q^2}.
\]
Consequently, for each \(C>K\), both extrema satisfy \(|x-p/q|\ge 1/(Cq^2\log q)\) for every sufficiently large \(q\), uniformly in \(p\). The two extrema can coincide. Whether they do coincide is the unresolved part of A048820. [Finite and asymptotic theorems](GoldenGapAudit.lean) · [Extension to arbitrary integer numerators](GlobalGoldenSeparation.lean)

Gayfulin and Shulga’s Theorem 3 gives a denominator of the form \((1.120927382110696\ldots\log q+O(\log\log q))q^2\). The strict improvement in the leading coefficient has a short expression. With \(u=\log\varphi\) and \(v=\log 2\), the earlier coefficient minus \(K\) is \((2u-v)^2/(uv^2)>0\). [Gayfulin–Shulga, Theorem 3](https://arxiv.org/html/1811.10139#S2.Thmtheorem3) · [Formal comparison](GoldenGapAudit.lean)

At the first Stern–Brocot row containing a reduced fraction, the denominator is bounded by a Fibonacci number. If \(D\) is the least index with \(q\le F_{D+2}\), this gives \(D\ge \log q/\log\varphi-1\). The exponent budget in the rational fan argument is \(m=\max(0,2(\lfloor\log_2q\rfloor+1)-D)\). Keeping the two terms together yields \(m\le K\log q+3\). Substituting into the finite exclusion theorem gives the displayed \(C(q)\). Monotonicity permits reduction of any fraction to lowest terms. The previously verified localization of all lower fixed points provides the margin for fractions outside the seed interval. [Finite fan argument](ExtremalFibonacciSeparation.md) · [Golden-ratio estimate](GoldenExtremalLaw.lean) · [Asymptotic limit](AsymptoticExtremalSeparation.lean)

The independent replay evaluates integer fan allowances at all denominators through 8,192, then on both sides of powers of two and Fibonacci jumps out to 1,024 bits. Lean proves the stated inequalities for the full infinite range. [Integer and numerical replay](verify_golden_extremal.py)
