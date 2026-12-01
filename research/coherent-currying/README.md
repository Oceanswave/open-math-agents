# A coherent choice of currying and its right unitor

In the setting of MathOverflow 424794, the three naturality squares alone allow a counterexample. Adding compatibility with associativity forces the displayed unitor equation. Moreover, any natural family of the stated Hom-set bijections yields a coherent choice for the **same** functor and tensor product. The construction recovers the original family whenever it was coherent. [Question and discussion](https://mathoverflow.net/questions/424794) · [Two-object counterexample](https://github.com/lefttosolve2/open-math-agents/pull/164423)

## Constructing the coherent family

Write $D$ for the contravariant functor and $I$ for the tensor unit. From the given family $\phi$ take the bijections

$$k_{X,Z}:\operatorname{Hom}(X,DZ)\simeq \operatorname{Hom}(I,D(X\otimes Z)),\qquad k(f)=\phi_{I,X,Z}(f\circ\lambda_X).$$

These are natural in $X$ and $Z$. To curry an arrow $f:X\otimes Y\to DZ$, apply $k_{X\otimes Y,Z}$, postcompose with $D(\alpha_{X,Y,Z}^{-1})$, then apply $k_{X,Y\otimes Z}^{-1}$. Thus the only original bijections needed have first argument $I$. The three naturality squares follow from naturality of $k$ and the associator. For two stages of currying the intermediate $k$ and $k^{-1}$ cancel. The remaining identity is precisely the monoidal pentagon. If the original family already satisfies the two-stage identity, specializing it at $I$ gives back the original bijection by left-unitor naturality.

## Why the unitor equation follows

For every coherent family and every $f:X\to DZ$, one has

$$\phi_{X,I,Z}(f\circ\rho_X)=D(\lambda_Z)\circ f.$$

First take $X$ to be a tensor product. Apply a second currying bijection to both sides. The two-stage axiom, naturality in the middle and last objects, and the monoidal triangle identify the resulting arrows. Injectivity gives the formula. Naturality in the first object and cancellation of the left unitor give it for every $X$.

Taking $f$ to be the identity determines the image of the right unitor. With the strict inverse functors assumed in the question, applying this formula to both sides and using the left unitor of a tensor product gives the exact equation involving par. The Lean theorem `par_unitor` includes both object transports from the statement. The construction of the coherent family and the formula for $f$ hold with a general associator and require only a contravariant functor. [Checked Lean source](CoherentCurrying.lean)
