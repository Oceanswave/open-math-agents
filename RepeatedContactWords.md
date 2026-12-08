# An explicit forbidden word for every binary palindrome

Let \(F\) be Minkowski’s question-mark function. Suppose \(x\) is a nondyadic fixed point in \([0,1)\) and is a local maximum of \(F(t)-t\). For each binary palindrome \(v\), the rule below produces a word of length \(5|v|+12\) that cannot occur sufficiently far along the binary expansion of \(x\). A single starting index works for every choice of \(v\). For a fixed local minimum in the lower seed interval, the same exclusions apply after complementing every digit. [Forbidden words](PalindromicContactLanguage.lean) · [Reflection](OrientedContactLanguage.lean)

Write \(L=|v|+2\). Multiply the digit matrices in reading order, using the upper and lower unit shear matrices for 0 and 1 respectively. The products for the words \(v01\) and \(v10\) have the same trace \(t\). Choose the pair \(S=10\) if \(t^2\ge 2^L+4\), and choose \(S=01\) otherwise. Write \(T\) for the reversed pair, \(P=vT\) and \(C=PP\). The forbidden word is the concatenation
\[
                     C^{\mathrm{rev}}\,S\,v\,T\,C .
\]
For example, the empty palindrome gives the forbidden word 101010010101. [Word and trace definitions](PeriodicForbiddenFactors.lean)

The two adjacent swaps force a necessary inequality between the expanding eigenvalue and \(2^L\). Finite exterior words introduce a multiplicative factor at most \((1+1/(bc))^4\), where \(b,c\) are the off-diagonal entries of the exterior matrix. Squaring the period matrix multiplies the product of its off-diagonal entries by \(t^2\). The separation between integer squares and \(2^L+2,2^L+3\), together with the determinant-one eigenvalue equation, gives enough room for this error. For the finitely many small traces the period length is smaller than the trace and Lean checks the inequalities directly. [Eigenvalue separation](UniformSwapGap.lean) · [Area growth](RepeatedSwapArea.lean) · [Small traces](SmallTracePeriods.lean)

An independent integer calculation checked every binary palindrome through length 22. Two periods on each side pass the numerical trace test in all 8,189 cases. One period passes in 8,180 cases. The Lean theorem covers all lengths. Whether the fixed-point set contains exactly five points remains open. [Integer check](verify_two_periods.py) · [Lean axiom audit](PeriodicContactAudit.lean)

