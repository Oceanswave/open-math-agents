# A common rational and binary split for two fixed points

Suppose the leftmost and rightmost fixed points of Minkowski’s question-mark function in the seed interval $(5/12,3/7)$ are distinct. Let $z=(2i+1)/2^{n+1}$ be the coarsest binary midpoint strictly between them, with binary parent $[i/2^n,(i+1)/2^n]$. The corresponding Stern–Brocot cell has endpoints $a/b,c/d$ and mediant $y=p/q=(a+c)/(b+d)$. Then $y$ lies strictly between the two fixed points and $?(y)=z$. Every rational in their open interval has denominator at least $q$, and equality uniquely determines $p/q$. Both centers lie in both parents. [Simultaneous minima](SimultaneousSplitMinima.lean)

Let $M=2^n$, $D=\max(12,\lfloor\log_2 q\rfloor+1)$, and $W=(D+2\operatorname{bitlength}(D+4)+8)q$. Rational separation at both extreme fixed points implies
$$Wiq+M\le WMp,\qquad WMp+M\le W(i+1)q.$$
Since both extremes are fixed and the map is increasing, every forward iterate of $z$ remains in the intersection of the two closed parents and $[5/12,3/7]$. Consequently, proving that every qualifying midpoint eventually escapes this explicit interval suffices for uniqueness. [Margins](CentralSplitMargins.lean) · [Orbit theorem](AlignedSplitOrbit.lean)

An independent search visits all intersecting parents in the seed through depth 8,192. Five cells pass the center and margin tests, at $(n,i)=(5,13),(9,215),(10,430),(14,6887),(16,27549)$. In four, the first image already exits the parent intersection. For the fifth, $z=27/64$, $?(z)=217/512$ and the next image is $7079/16384>3/7$. This excludes every witness up to the stated depth. Eventual escape at arbitrary depth remains open. [Exact search](verify_simultaneous_split.py)

The minimum-denominator estimate also controls repeated binary words at overlapping positions. For either extreme, the length-$L$ words starting at positions $0$ through $D$ are pairwise distinct whenever $D\ge12$, $L\ge16$ and $L>D+\lfloor\log_2(D+2\operatorname{bitlength}(D+4)+8)\rfloor$. The proof constructs the rational with the corresponding repeating binary tail and reduces its fraction before applying the denominator estimate. [Repeated-window bounds](DistinctExtremalWindows.lean)

