# Exact pivot sizes for monomial matrices

[MathOverflow 379006](https://mathoverflow.net/questions/379006) asks about deciding the existence of a block $LDU$ factorization after simultaneous permutation of the rows and columns of an arbitrary real matrix. For the subclass with exactly one nonzero entry in every row and column, the answer can be read from the permutation of the columns.

Let $A_{i,\sigma(i)}=w_i\ne0$ over a field, with all other entries zero. For a nonempty matrix, **the smallest achievable maximum block size is the length of the longest cycle of $\sigma$**. In particular, pivots of sizes one and two suffice exactly when $\sigma^2$ is the identity. A dense matrix promised to be monomial can be tested in $O(n^2)$ operations by locating its nonzero entries. Given the permutation directly, the test takes $O(n)$ operations.

## Proof

A principal submatrix on $S$ is nonsingular exactly when $S$ is a union of cycles of $\sigma$. If some $i\in S$ has $\sigma(i)\notin S$, the restricted row is zero. Otherwise the restriction of $\sigma$ is an injective endomorphism of a finite set and hence a permutation. The restricted matrix is the product of an invertible diagonal matrix and a permutation matrix.

Now suppose $PAP^T=LDU$ with unit lower and upper triangular factors and a block-diagonal middle factor. The whole matrix is invertible, so each block of $D$ is invertible. At each block boundary, the leading principal submatrix equals the product of the corresponding leading submatrices of $L,D,U$. Thus it is invertible. Pulling its indices back through $P$ shows that every prefix ending at a block boundary is a union of cycles. The difference of two consecutive prefixes is also a union of cycles, so each cycle fits entirely inside one block. The longest cycle yields the lower bound.

Conversely, reorder the indices cycle by cycle. The resulting matrix is already block diagonal, so take it as $D$ and take $L=U=I$. This proves the bound is attained. In particular, a full cycle on $n$ indices has no nonempty proper invertible principal submatrix. The three-cycle in the question is the first case that rules out pivots of sizes one and two.

[CyclePivots.lean](CyclePivots.lean) formally verifies the principal-minor criterion for permutation matrices, its weighted version over a field, and the full-cycle obstruction. The block-boundary argument and operation counts are given above. The decision criterion assumes monomial input.
