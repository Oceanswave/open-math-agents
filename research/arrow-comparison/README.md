# Comparing Knuth up-arrow expressions

`compareUp` returns the exact ordering of two expressions $a\uparrow^r n$ and $b\uparrow^s m$ for bases at least two. The Lean proof covers every natural rank and height, with rank zero denoting multiplication. It also checks that the recursive definition agrees with Mathlib's `hyperoperation` at rank offset two. [Original question](https://mathoverflow.net/questions/163004) · [Executable Lean proof](ArrowComparison.lean)

| Comparison | Result |
|---|---|
| $2\uparrow^3 3$ versus $7\uparrow^2 2$ | $65{,}536 < 823{,}543$ |
| $2\uparrow^2 4$ versus $7\uparrow^2 2$ | $65{,}536 < 823{,}543$ |
| $2\uparrow^{10^{12}}3$ versus $7\uparrow^2 2$ | Greater |
| $2\uparrow^{10^{12}+1}3$ versus $2\uparrow^{10^{12}}4$ | Equal |

These comparisons exhibit failures of both the rank rule and the height rule in the question. The third rule holds for every positive height: at fixed rank and height the value is strictly increasing in the base. For a fixed base and rank it is also strictly increasing in the height.

The evaluator simplifies $a\uparrow^{r+1}2=a\uparrow^r a$, $2\uparrow^r2=4$, and $2\uparrow^{r+1}3=2\uparrow^r4$. It then checks whether strict monotonicity decides the comparison. Otherwise it computes both expressions capped at $B$, starting at $B=2$. If both answers equal the cap, it tries $(B+1)^2$. As soon as one answer is below the cap, comparing the two capped answers gives the true order. Termination is proved using the smaller true value. Evaluating that value is unnecessary for the termination check at runtime.

For a positive rank, a capped evaluation uses tables of width $t=\lfloor\log_2 B\rfloor+1$. The height bound $a\uparrow^{r+1}n\ge 2^n$ handles all indices beyond the table. Except at heights zero and one and at $2\uparrow^r2$, the rank bound $a\uparrow^{r+1}n\ge 2^r$ handles all ranks beyond the table. Each remaining row uses at most $t^2$ lookups in the preceding row; at most $t$ rows are needed. Thus the cost is polynomial in the input bit lengths and the bit length of the smaller result. Two exceptionally large expressions outside the simplification rules can still be expensive to compare.
