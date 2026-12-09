# A rational test that would prove at least nine fixed points

Let $F$ be Minkowski’s question-mark function. Take a reduced fraction $x=p/q$ in $(5/12,3/7)$ with $q>12$. Write $F(x)=j/2^n$ in lowest terms, and set $t=q^2|F(x)-x|$ and $M=q^2/2^n$. The following are sufficient conditions for **at least nine distinct fixed points** on $[0,1]$. Each row requires both inequalities.

| Maximum $t$ | Maximum $M$ |
|---|---|
| $242/1967$ | $1.505522406331$ |
| $49/400$ | $1.522213039880$ |

The remaining search is for a fraction satisfying a row. Previously proved necessary conditions produce a fraction with $t<242/1967$ if additional fixed points exist. They leave its $M$ unrestricted. [Calibrated theorem](CalibratedBarrierEnvelope.lean) · [Earlier necessary condition](ContinuantReturn.md)

For any $0<v\le1$, every $z$ with $q^2|z-x|\le v$ obeys

$$q^2|F(z)-x|\le t+M F(v).$$

Whenever $t+M F(v)<v$, the closed interval $[x-v/q^2,x+v/q^2]$ maps into its interior. Its left endpoint has positive displacement and its right endpoint negative displacement. The seed endpoints $5/12$ and $3/7$ have the opposite signs. Continuity gives three fixed points below $1/2$, and reflection gives three above it, in addition to $0,1/2,1$. [Local bound and nine-point proof](RationalBarrier.lean)

Both rows use $v=1568319/9180239$, whose value under $F$ is exactly $2234491372561/2^{46}$. The test is nearly optimal among bounds using only $t+M F(v)<v$. For $c=242/1967$, the supremum of $(v-c)/F(v)$ over $0<v\le1$ lies between $1.505522406331$ and $1.505522406333$. At $c=49/400$, it lies between $1.522213039880$ and $1.522213039882$.

The lower endpoint in each case follows from the displayed rational probe. To verify the upper endpoint $U$, partition the entire unit interval into Farey cells and check that the right endpoint of each cell is at most $c+U F(x_{\rm left})$. Monotonicity gives $v\le c+U F(v)$ throughout that cell. The two trees have 371 and 365 nodes, respectively, with maximum depth 45. All decimal constants above are exact terminating rationals. [Envelope proof](BarrierEnvelope.lean) · [Independent integer replay](verify_barrier_envelope.py)
