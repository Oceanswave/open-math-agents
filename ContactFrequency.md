# Binary digits at a fixed local extremum of Minkowski's question-mark displacement

Let \(F\) be Minkowski's question-mark function on \([0,1]\). Suppose \(0<t<1/2\), \(F(t)=t\), and \(F(x)-x\) has a local extremum at \(t\). At a maximum read the ordinary binary expansion of \(t\). At a minimum interchange its zeros and ones. Call the resulting infinite word \(s\).

**Theorem.** The zeros of \(s\) have a limiting frequency \(\alpha\), the same computable irrational number for every such extremum. The set of these \(t\) has Hausdorff dimension zero. No suffix of \(s\) is recurrent, where recurrence means that every finite factor of that suffix occurs arbitrarily far to the right. An exact enclosure is
\[
  \frac{110175}{568786}<\alpha<\frac{469291}{2422747}.
\]
The two fractions differ by \(1/1378024575142\). The conclusions impose necessary conditions on a fixed contact. Existence of such a point remains open.

## Supporting secants in a Farey interval

By the reflection identity \(F(1-x)=1-F(x)\), it suffices to treat a maximum, allowing its coordinate to lie above \(1/2\) after reflection. An interior fixed point other than \(1/2\) is irrational. Indeed \(F\) takes rational values at rationals with dyadic images, and the dyadic exclusions apply to a fixed point and its reflection. Both digits therefore occur infinitely often.

At a sufficiently late binary prefix of length \(k\), write \(a/b<c/d\) for the Farey endpoints, \(j\) for the dyadic index and \(D=2^k\). These intervals shrink to the fixed point. Put \(X(v)=(a+cv)/(b+dv)\), \(z=(bt-a)/(c-dt)>0\) and \(\Phi(v)=F(v/(1+v))\). Farey conjugacy gives \(D F(X(v))=j+\Phi(v)\), so \(\Phi(z)\) is the value of the binary suffix. Unimodularity gives \(X(v)-X(z)=(v-z)/((b+dv)(b+dz))\). Local maximality on the whole late interval gives
\[
  \Phi(v)-\Phi(z)\le D(v-z)/((b+dv)(b+dz))\qquad(v\ge0).
\]
See [ContactSecantOrder](ContactSecantOrder.lean).

The digit matrices, in chronological product order, are
\[
 L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\1&1\end{pmatrix}.
\]
For a word of length \(h\) with product \(C\), the denominator row \(\ell=(b,d)\) evolves to \(\ell C\) and \(D\) evolves to \(2^hD\). Write \(e(v)=(1,v)^T\), \(g_C(\ell,v)=\ell C e(v)/(\ell e(v))\), and let \(z,u\) be the suffix parameters before and after this word. Applying the support inequality at each end, with test parameter taken from the other end, gives the following order test. If both \(g_C(\ell,z)\) and \(g_C(\ell,u)\) exceed \(2^{h/2}\), then \(z\le u\). If both are smaller, then \(z\ge u\). For example, expansion makes the secant coefficient at the second interval strictly smaller, so \(z>u\) would contradict the two inequalities after addition. Since \(\Phi\) is strictly increasing, this also compares the two binary suffixes lexicographically. See [expansion](MixedReturnSign.lean) and [contraction](ContractingSecant.lean).

## Two return words and their trace test

At a maximum the established [spacing theorem](ContactZeroSpacing.lean) gives three, four, or five consecutive ones between late zeros. Among the [forbidden factors](CriticalDigitMotifs.lean) are consecutive gap sizes \((3,3),(4,3),(5,3)\). Once a gap has a late predecessor, it cannot have size three. Thus a suffix is tiled by \(P=01111\) and \(Q=011111\). Use labels 0 and 1 for \(P,Q\). Every concatenated infinite sequence beginning with \(P\) lies lexicographically before every one beginning with \(Q\), since the next word begins with a zero. Both labels occur infinitely often, since a constant tail of labels would make \(t\) rational.

Let \(M,N\) be the matrices of the current two words of lengths \(m,n\). Put \(x=\operatorname{tr}M,\ y=\operatorname{tr}N,\ w=\operatorname{tr}(MN)\). The initial trace triple is \((6,7,40)\). The recursion has just two operations, replacing \(P\) by \(PQ\), or replacing \(Q\) by \(QP\). The trace triples become \((w,y,yw-x)\) and \((x,w,xw-y)\) respectively by Cayley–Hamilton and cyclicity of trace. Consequently
\[
 x^2+y^2+w^2-xyw=5,\qquad 3\le\min(x,y),\quad w\ge\max(x,y).
\]
The lengths are coprime, because each operation adds one to the other in the sense \((m,n)\mapsto(m+n,n)\) or \((m,m+n)\). Each of \(x,y,w\) has parity opposite to \(m,n,m+n\), respectively. For instance \(yw\) is even since \(n\) and \(m+n\) cannot both be even. The other mutation uses the same argument with \(m\) in place of \(n\). The word matrices are positive integral matrices of determinant one. Their Perron roots \(A,B\) are at least three, since the individual traces start at least six and never decrease.

To decide the effect of a mixed pair, consider the closed interval between the two positive left Perron rays and the interval between the two positive right Perron rays. For all pairs of rays \(\ell,v\) in these intervals the gain of \(MN\), and also that of \(NM\), satisfies
\[
                       w^2-8<g^2<w^2.
\]
Here \(v\) as a ray is represented by \(e(v)\). For details see [the four corner evaluations](ReturnEigenrays.lean), [the cone estimate](ReturnConeDirection.lean) and [the gap proof](UnimodularReturnGap.lean). Explicitly, for \(K=AB,\ h=w-K-1/K\), the trace invariant gives
\[
 h((A-1/A)(B-1/B)+h)=1.
\]
The bracket equals \(w-A/B-B/A>0\), using \(w\ge\max(A,B)\) and \(\min(A,B)\ge3\). Thus \(h>0\). Polarizing the two-dimensional Cayley–Hamilton identity gives
\(MN+NM=xN+yM+(w-xy)I\).
At the four left/right Perron corners the gains are \(K,K+h,K+Ah/(A-1/A),K+Bh/(B-1/B)\). Interior ratios are weighted averages of the corners with positive pairing weights. The identity implies \(hK<3/2\), and \(A/(A-1/A),B/(B-1/B)\le9/8\). These estimates give the displayed bounds. The reversed product follows by interchanging \(M\) and \(N\).

For \(H=m+n\ge11\), either \(w^2<2^H\) or \(w^2\ge2^H+8\). For even \(H\), \(w\) is odd and \(2^{H/2}\) even. For odd \(H\), \(w\) is even. Equality with \(2^H\) is impossible, and \(w^2=2^H+4\) would give \((w/2-1)(w/2+1)=2^{H-2}\), two powers of two differing by two, forcing \(H=5\). This proves a strict common direction of change for both mixed words and all pairs in the two cones. See [MixedReturnSign](MixedReturnSign.lean).

These cone estimates apply to actual suffixes and late actual past rows. A positive word matrix \(\left(\begin{smallmatrix}a&c\\ b&d\end{smallmatrix}\right)\) acts on right slopes by \(T(v)=(b+dv)/(a+cv)\). At its Perron slope \(p\) with root \(A\),
\[
                   T(v)-p=(v-p)/((a+cv)A).
\]
Thus \(T(v)\) is between \(v\) and \(p\), with distance to \(p\) at most \(|v-p|/3\). Its image of the positive half-line is bounded. Along an infinite tiling, right slopes obey \(v_j=T_j(v_{j+1})\) because the two coordinate columns are related by the word matrix. Their distances from the right Perron interval are bounded and shrink by at least a factor three at each backward step. They belong to that interval. The past rows evolve forwards by the transpose action, so their distances to the left Perron interval tend to zero. By continuity on the compact normalized intervals and the strict uniform gain margins, the same decision applies to every sufficiently late mixed pair in that tiling. The cutoff may depend on the level and on the point. See [ReturnConeAttraction](ReturnConeAttraction.lean).

## Iteration and its consequences

Suppose the mixed pair expands. The factor 100 in the current label sequence is eventually forbidden, since the suffix beginning with 1 is lexicographically larger than the suffix two labels later beginning with 0. After a sufficiently late 1 there can therefore be no 00. Pair every 0 with its following 1. A suffix is tiled by \(P'=PQ,\ Q'=Q\). In the contracting case, 011 is eventually forbidden by the reversed order test. After a sufficiently late 0 there is no 11, so a suffix is tiled by \(P'=P,\ Q'=QP\). Both regroupings preserve the ordering of different labels since their images in the previous alphabet start with the respective old labels. Both new labels must still occur infinitely often. This proves that for **each finite iteration** a suffix of the original word is tiled by that iteration's deterministic pair. No uniform choice of suffix is needed.

Each expanding word has Perron root larger than \(2^{m/2}\), and each contracting word has Perron root smaller than \(2^{n/2}\). This holds initially by the traces 6 and 7. For a new mixed word with Perron root \(E\), \(E^2=w^2-2-E^{-2}\). The trace decision therefore proves the relevant strict inequality. Both operations occur infinitely often. Otherwise one matrix, say \(M\), would remain fixed and the repeatedly updated \(N\)'s would have the form \(N_0M^r\). Their traces divided by \(A^r\) converge to a strictly positive number by the positive Perron projection of \(M\). Since \(A>2^{m/2}\), these words eventually expand, contrary to their classification. If \(N\) remains fixed then \(B<2^{n/2}\) gives the opposite contradiction for the words \(M_0N^r\). Both word lengths thus tend to infinity.

Let \(i,j\) count zeros in \(P,Q\). Initially \(in-jm=1\), and either operation preserves it. The two fractions \(i/m,j/n\) enclose the limiting lower and upper digit densities of any admissible word, since at a fixed level only a finite prefix and the single last partial word can affect a prefix count beyond the bounds for complete words. The intervals are nested with width \(1/(mn)\), giving a single computable \(\alpha\). Since both ends move infinitely often, \(\alpha\) is strictly between each pair. A rational strictly between these Farey neighbors has denominator at least \(m+n\), proving irrationality. The [integer replay](farey_return_directive.py) computes the stated enclosure.

For each \(s_0>0\), choose a level with \(2^{-s_0m}+2^{-s_0n}<1\). After any one fixed initial prefix, the binary cylinders given by \(k\) successive tiles have total \(s_0\)-cost at most \((2^{-s_0m}+2^{-s_0n})^k\). Taking the union over countably many initial prefixes and then reflecting for minima proves dimension zero.

Finally, fix a factor length \(d\) and use a level past the initial one with \(\min(m,n)>d\). At every such level the longer word ends in the entire shorter word, so the last \(d\) symbols of the two possible predecessors coincide. A recurrent length-\(d\) factor must occur in the late tiling. It is internal to a tile or crosses one boundary. In either case it occurs in the image of the Fibonacci infinite word under \(0\mapsto P,\ 1\mapsto Q\), since that word contains both 01 and 10. The image is Sturmian. Indeed the initial map is the composition \(U^4 V\) for \(U(0)=01,U(1)=1,V(0)=0,V(1)=01\), and each update composes on the right with \(U\) or with \(0\mapsto0,\ 1\mapsto10\). These are elementary Sturmian morphisms. It follows that there are at most \(d+1\) recurrent factors of length \(d\). See [Berthé, de Luca and Reutenauer](https://www.irif.fr/~berthe/Articles/Involution.pdf).

If a suffix of the candidate were recurrent, its complexity would therefore be at most \(d+1\) at every length. Aperiodicity and Morse–Hedlund make it exactly \(d+1\), so the suffix is Sturmian. A real number with Sturmian binary digits has irrationality exponent at least \(5/3+4\sqrt{10}/15>2\). Yet every lower fixed contact is [badly approximable](ContactBadApproximation.lean), a property preserved by reflection and nonconstant rational affine maps, including finite binary shifts. This contradiction proves the last conclusion. See [Bugeaud and Kim, Theorem 4.3](https://arxiv.org/abs/1510.00279).

The symbolic induction, dimension argument and recurrence consequence above are mathematical proofs. The linked Lean files check the local contact, matrix and order lemmas. A Lean theorem composing the full symbolic induction is still outstanding.

