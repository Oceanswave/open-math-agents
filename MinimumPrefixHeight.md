# The least rational denominator in a fixed point’s binary prefix

Let $x$ be the least or greatest fixed point of Minkowski’s question-mark function in $(5/12,3/7)$. At depth $N$, put $M=2^N$ and $i=\lfloor Mx\rfloor$. Let $q$ be the least positive denominator of any fraction in the closed interval $[i/M,(i+1)/M]$. Write $D=\max(12,1+\lfloor\log_2 q\rfloor)$. For every $N\ge16$,

$$2^N\le [D+2(1+\lfloor\log_2(D+4)\rfloor)+8]q^2.$$

To compute $q$ one may look for the first positive integer satisfying $iq\le M\lfloor(i+1)q/M\rfloor$. A faster certificate uses fractions $a/b,c/d$ strictly bracketing the cell with $bc-ad=1$. When their mediant lies in the cell, the minimum denominator is exactly $b+d$. The proof establishes termination of the mediant search for interior cells. [Minimum and certificate](LeastDyadicDenominator.lean) · [Dyadic bound](BinaryRationalShadow.lean)

The project checker accepted a reduction of extremal uniqueness to uniqueness among seed fixed points passing this single minimum-height test at every depth. The proof that the separated fixed points pass the test also passed the checker. Uniqueness under the test remains open. [Reduction](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R2.lean) · [Reduction verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R2-verdict.json) · [Proof verdict](project-extremal-separation/oeis-a048820.R1.H3.R16.H1.R2.H1.R2.H2-verdict.json)

There is also a restriction on repeating digits. If the address begins with $n$ arbitrary bits followed by $k$ copies of an $h$-bit word, put $d=n+h$. When $d\ge12$ and $n+hk\ge16$,

$$n+hk\le 2d+\left\lfloor\log_2\big(d+2(1+\lfloor\log_2(d+4)\rfloor)+8\big)\right\rfloor.$$

Indeed, the ultimately periodic binary fraction has denominator at most $2^n(2^h-1)$ and belongs to that same closed prefix interval. In particular neither extreme fixed point can start with three copies of any nonempty word. For periods below twelve the proof checks the common 33-bit prefix directly. A seed fixed point beginning with such a cube would therefore force at least **nine** distinct fixed points on the unit interval. [Periodic bound](PeriodicExtremalPrefixes.lean) · [All initial periods](CubeFreeInitialAddress.lean) · [Nine-point implication](MinimumHeightAudit.lean)

An independent batched Stern–Brocot search agrees with direct denominator enumeration on all 8,190 dyadic cells at depths 1 through 12. It also checks all 2,034 intersecting seed cells at depths 16 through 2,048 against the height bound. [Integer replay](verify_minimum_prefix_height.py)

