# A dyadic orbit forced by an additional fixed point

Write $F$ for Minkowski’s question-mark function and $F^k$ for its $k$-fold iterate. If the five-fixed-point conjecture fails, at least one of the following holds.

* There is a reduced $p/q$ in $(5/12,3/7)$ with $q>2^{11,432,737}$ and $q^2|F(p/q)-p/q|<49/400$.
* There is an odd numerator $j$ and an exponent $n>22,865,462$ such that, with $y=j/2^n$, every iterate satisfies $2^n|F^k(y)-y|\le 1/64$. For every $k\ge6$ this quantity also exceeds or equals $3/256$. The first iterate lies between $7/1024$ and $127/16384$ in these same units. A fixed point in $(5/12,3/7)$ lies between $3/256$ and $1/64$ units from $y$ on the same side as the iterates.

The second alternative gives an interval of width $2^{-n}/256$ containing a fixed point and every iterate of $y$ from the sixth onward. Both alternatives remain open. [Main theorem](DyadicOrbitAlternative.lean) · [Signed orbit bound](TrappedFirstReversalOrbit.lean) · [Fixed point and iterate enclosures](OrbitSixSteps.lean)

The proof starts at the first reversed edge in the Farey mesh. Five exact linear incompatibilities bound its angular parameter, signed displacement and mass. Those bounds force another reversed edge at the same center two levels later. Its binary interval is invariant under $F$. A signed coordinate system identifies ordinary Farey mediants as graph points in that interval. Nine comparisons against such graph points give six successive lower bounds and three upper bounds. The lower comparisons can begin at any iterate. [Parameter bounds](FirstReversalParameterBox.lean) · [Graph coordinates](OrientedQuestionChart.lean) · [Comparison lemmas](OrbitProbeBounds.lean)

The independent replay reads the probe words from the Lean source, reconstructs each mediant and checks each bound with rational arithmetic. Run `python3 verify_dyadic_orbit_alternative.py` to replay those checks. The full Lean build is in `verify.sh`. [Exact replay](verify_dyadic_orbit_alternative.py)
