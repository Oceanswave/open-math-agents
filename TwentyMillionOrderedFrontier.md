# The common binary prefix after twenty million Farey rows

Every fixed point of Minkowski’s question-mark function in $(0,1/2)$ has the same first 22,865,466 binary digits. Lean identifies their common integer part after multiplication by $2^{22{,}865{,}466}$. At the next binary digit the two ends of the certified interval differ. [Integer prefix theorem](FareyFrontier20000000.lean)

Starting from the previously certified row 12,000,000, six blocks extend the calculation to row 20,000,000. The final adjacent fractions $a/b<c/d$ obey $bc-ad=1$ and $b+d>2^{11{,}432{,}737}$. No reversed adjacent edge can occur through row 22,865,466. [Final endpoint certificate](GapJump20000000.lean) · [Proof of the row bound](FareyFrontier20000000Span.lean)

If a sixth fixed point exists, some reduced $p/q\in(5/12,3/7)$ satisfies both $q>2^{11{,}432{,}737}$ and $q^2|?(p/q)-p/q|<8/65$. The uniqueness of the lower fixed point remains open. [Combined witness theorem](FareyFrontier20000000Audit.lean) · [Independent integer replay](verify_twenty_million_frontier.py)

