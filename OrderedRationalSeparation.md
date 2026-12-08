# Sixteen earlier Farey rows sharpen the rational obstruction

If Minkowski’s question-mark function has any fixed point beyond the five conjectured, there is a reduced fraction $p/q$ strictly between $5/12$ and $3/7$ such that

$$
q>2^{5{,}716{,}233},\qquad q^2\,|?(p/q)-p/q|<\frac{21}{170}.
$$

A proof that every fraction in this range has normalized displacement at least $21/170$ would settle A048820. The universal bound remains open. [Counterexample and sufficient condition in Lean](OrderedRationalSeparation.lean)

At the first row containing a reversed adjacent edge, every earlier row in the interval has its negative vertices before its positive vertices. Follow the older endpoint of the reversed edge back to its birth and orient the interval toward the new crossing. Every earlier vertex on that side has positive oriented displacement. [Sign ordering](OrderedFanAncestors.lean) · [Propagation to older vertices](OrderedAncestorCoordinates.lean)

For an earlier vertex write $u$ for its denominator divided by the birth denominator, $h$ for the oriented numerator determinant, and $j$ for its oriented displacement in dyadic index units. Its normalized displacement is exactly $u^2(z+jM)-hu$, with $z$ and $M$ defined by the birth vertex. When a mediant is undone the replaced endpoint takes the differences of the two denominators and the two determinants. Its new index coordinate is twice its old index coordinate minus its neighbor’s. The formal proof tracks the actual row and both choices at each step. [Coordinate identities](OrderedAncestorCoordinates.lean) · [Backward recurrence](FareyAncestorTrace.lean) · [Birth values](BirthParentVectors.lean)

The ordered constraints on the preceding 16 rows contradict a uniform floor of $21/170$. An exact certificate has 295 leaves, each a positive linear combination of three inequalities that produces a contradiction. The earlier two-fan model satisfies the higher floor $1017/8192$ in isolation. The same model provably fails the ordered ancestor constraints. [Exact certificate](CertifiedOrderedAncestorTrees.lean) · [Independent replay](verify_ordered_ancestor_floor.py) · [Comparison theorem](OrderedRationalSeparation.lean)

