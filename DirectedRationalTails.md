# Rational holes between fixed points and a directed covering criterion

Let \(F\) be Minkowski’s question-mark function on \([0,1]\). Any two fixed points \(a<b\) enclose a rational \(r\) for which \(F(r)\) is also rational, both lie strictly between \(a\) and \(b\), and
\[
                 |F(r)-r|\ \geq\ (b-a)/64.
\]
The open interval with endpoints \(r,F(r)\) contains no fixed point. This estimate holds on the entire unit interval. [Lean theorem](UniformFixedSetHoles.lean)

## The geometric estimate

Choose a dyadic ordinate cell of width \(h\geq(b-a)/4\) strictly between \(a\) and \(b\). Its endpoints and its one-quarter and three-quarter points have rational preimages. If the two outer Farey denominators are \(B,D\), the three consecutive spatial gaps are
\[
       \frac1{B(2B+D)},\qquad
       \frac3{(2B+D)(B+2D)},\qquad
       \frac1{D(B+2D)}.
\]
For \(B\leq D\), the middle gap is at most the first. For \(D\leq B\), it is at most the last. The corresponding ordinate gaps are \(h/4,h/2,h/4\). If all four displacements had absolute value below \(h/16\), the middle spatial gap would exceed both outer ones. Monotonicity keeps all four preimages between the fixed endpoints. It also excludes a fixed point strictly between \(r\) and \(F(r)\). [Quarter-point inequalities](QuarterGapRigidity.lean) · [Dyadic cell selection](DyadicInteriorScale.lean)

## What a finite signed cover proves

Put \(L=5/12\), \(R=3/7\). Suppose both signed covers at cutoff \(Q\) cover \([L,R]\). For any fixed \(L\leq a<b\leq R\) and every \(r\in[a,b]\),
\[
          |F(r)-r|<\frac{1}{(Q+1)^2},\qquad b-a<\frac{64}{(Q+1)^2}.
\]
To see the first inequality when \(F(r)>r\), let \(z\) be the least fixed point in \([r,b]\). Then \(F(r)\leq z\) and \(F(t)\geq t\) on \((r,z)\). A left-hand approximant \(s=p/q\) covering \(z\) has \(F(s)<s<z\) and \(z-s<1/q^2\). Hence \(s\leq r\), giving \(F(r)-r\leq z-s<1/(Q+1)^2\). The opposite sign uses the greatest fixed point in \([a,r]\). The rational-hole theorem then bounds \(b-a\). [Nearest fixed points](NearestFixedSigns.lean) · [Cover diameter](SignedCoverDiameter.lean)

## One finite test for a rational input

Take rational \(r\in[0,1]\) with \(y=F(r)\in[L,R]\) and \(y\ne r\). Write \(|y-r|=N/D>0\) with positive integers \(N,D\). Put
\[
             Q=\left\lfloor\sqrt{\left\lfloor(D-1)/N\right\rfloor}\right\rfloor .
\]
This is the least cutoff with \(1/(Q+1)^2\leq |y-r|\).

* If \(r<y\), cover the closed interval \([y,R]\). Use rational drift intervals and intervals \((s,s+1/q^2)\) for \(s=p/q\in[0,1]\) with \(F(s)<s\) and \(q>Q\).
* If \(y<r\), cover the closed interval \([L,y]\). Use rational drift intervals and intervals \((s-1/q^2,s)\) for \(s=p/q\in[0,1]\) with \(s<F(s)\) and \(q>Q\).

A drift interval has rational endpoints \(t,F(t)\), with \(t\) rational in the unit interval. Every interval in a certificate is open, and a finite list must cover both endpoints of the specified closed interval. Finite rational endpoints make the check exact. [Cutoff proof](ExactTailCutoff.lean) · [Rational boundary lemma](RationalOnlySignedCovers.lean)

**The original five-fixed-points statement is equivalent to the success of this one directed test for every eligible rational input.** Under uniqueness, the existing full covers restrict to the stated intervals. In the other direction, two lower fixed points provide a rational witness by the geometric estimate. Its nearest fixed point in the direction of displacement defeats the directed test at the prescribed cutoff. [Lean equivalence](RationalTailAudit.lean) · [Obstruction proof](DirectedRationalTails.lean)

Lean proves every eligible input with displacement at least \(1/(2^{5716230}+1)^2\) passes. The independent two-billion-level calculation extends this sufficient condition to \(1/(2^{1143227810}+1)^2\). The unbounded tests at smaller displacements remain open. [Kernel-certified range](ExactTailCutoff.lean) · [Extended computation](TwoBillionFarey.md)

The independent rational checker reconstructs and verifies 12 examples from depths 4 through 256. The depth-256 input uses 21 drift intervals. Each overlap is strict and every function value is recomputed by Euclidean descent. [Checker](verify_directed_tails.py) · [Inputs, cutoffs and chain hashes](directed-tail-examples.txt) · [Four accepted project checker verdicts](project-directed-tails)

