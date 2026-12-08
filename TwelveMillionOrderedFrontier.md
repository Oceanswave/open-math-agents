# All lower fixed points share 13,718,631 binary digits

For every fixed point $x$ of Minkowski’s question-mark function in $(0,1/2)$, the integer $\lfloor 2^{13{,}718{,}631}x\rfloor$ has the same explicitly defined value. The two rational endpoints of the certified Farey interval fall on opposite sides of the very next binary boundary. [Common prefix and next-digit split](FareyFrontier12000000.lean)

The proof extends the checked Farey construction from 10,000,000 to 12,000,000 rows. The final endpoints have the form $a/b,c/d$, with $bc-ad=1$ and $2^{6{,}859{,}316}<b+d$. The project’s rational separation theorem therefore applies to every reduced proper fraction of denominator $19<q\le 2^{6{,}859{,}316}$. [Endpoint certificate](GapJump12000000.lean) · [Separation theorem](RationalGapExponent6859316.lean)

An additional fixed point would force a reduced fraction $p/q\in(5/12,3/7)$ with $q>2^{6{,}859{,}316}$ and $q^2|?(p/q)-p/q|<21/170$. Any reversed adjacent Farey edge would occur strictly after row 13,718,631. These are necessary conditions. The five-fixed-point conjecture remains open. [Combined theorem](FareyFrontier12000000Audit.lean) · [Independent integer replay](verify_twelve_million_frontier.py)

