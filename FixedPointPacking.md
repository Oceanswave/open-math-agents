# How many fixed points can be separated at a given scale?

Let \(F\) denote Minkowski’s question-mark function on \([0,1]\). If an interval of length \(D\) contains at least two fixed points spaced at least \(\delta>0\) apart, every finite set of such points has cardinality at most
\[
                         64(D/\delta)^{31/32}.
\]
This holds for every interval, including arbitrarily small intervals around a possible extra root. For \(0<\delta\le D\), the fixed points in that interval can also be covered by at most this many closed balls of radius \(\delta\), centered at fixed points. Consequently the full fixed-point set has Assouad dimension at most \(31/32\). The kernel separately proves its Hausdorff dimension is at most \(31/32\), improving the earlier \(49/50\). [Packing theorem](FixedSetPacking.lean) · [Finite covers](FixedPointNets.lean) · [Hausdorff measure and dimension](FixedPackingDimension.lean)

## A larger rational gap

Every two fixed points \(a<b\) enclose a fixed-point-free rational open interval of length at least \(341(b-a)/15360\). To obtain it, take a dyadic ordinate cell of width \(h\ge(b-a)/4\) strictly within \((a,b)\). Use its endpoints and its relative ordinates \(9/128,119/128\). On the unit Farey row their preimages are \(4/19,15/19\). With parent denominators \(B,D\), the three consecutive spatial gaps \(u,v,w\) satisfy
\[
 u=\frac4{B(15B+4D)},\qquad v=\frac{209}{(15B+4D)(4B+15D)},\qquad
 w=\frac4{(4B+15D)D}.
\]
If \(B\le D\), then \(4v\le11u\). Otherwise \(4v\le11w\). For the ordinate gaps the middle gap times four exceeds either outer gap times eleven by \(341h/128\). Errors bounded by \(e\) at each of the four vertices change this comparison by at most \(30e\). Some rational vertex therefore differs from its image by at least \(341h/3840\). The drift interval at that vertex contains no fixed point. [Seven-level calculation](SevenLevelFixedHoles.lean) · [Rational hole and split](FixedGapSplitting.lean)

## Counting separated points

Split a finite set at a hole between its smallest and largest points. The two children occupy total length at most \(\kappa D\), where \(\kappa=15019/15360\). For \(s=31/32\), concavity gives
\[
 x^s+y^s\le2((x+y)/2)^s\le D^s
 \qquad (x+y\le\kappa D).
\]
The inequality \(2(\kappa/2)^s<1\) is a rational comparison after raising both sides to the 32nd power. A singleton child contributes one point regardless of its zero diameter. Since \(\kappa^s\le63/64\) and \(D\ge\delta\), the factor 64 absorbs that point. Induction on the finite set proves the packing estimate. A maximal separated set then supplies the balls in the covering result. [Weight inequalities](FixedGapWeights.lean) · [Independent check of constants](verify_fixed_packing.py)

## Consequence for the unbounded arithmetic search

A reversed edge at depth \(n\) contains a fixed point in its matched dyadic interval of width \(2^{-n}\). Two reversed edges cannot be adjacent, because the same Farey vertex would need both displacement signs. The chosen fixed points are therefore separated by at least \(2^{-n}\).

For every \(m\ge1\), **any \(m\) consecutive indices in any row contain at most \(64m^{31/32}\) reversed edges**. Over a full row, all such roots lie in the lower seed of width \(1/84\), so the total is at most \(\max(1,64(2^n/84)^{31/32})\). These bounds hold at unbounded depths. They allow a single persistent reversed edge, whose existence remains open. [Arithmetic count theorems](ReversalPacking.lean) · [Axiom audit](FixedPackingAudit.lean)

