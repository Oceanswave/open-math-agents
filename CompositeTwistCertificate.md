# All thirteen composite character sums

The finite even Tunnell step has 251 surviving squarefree inputs. The project checker has verified the completeness of the lists of 238 primes and thirteen products of two distinct primes. It also verified existence and uniqueness of the walk used to compute the character sums.

For each composite input, Lean evaluates the quadratic character times the normalized level-64 modular-symbol path in blocks of at most 128 terms. It adds the certified block values, proves that the resulting sum is nonzero, and transfers that result to every walk satisfying the defining recursion. The project checker accepted the complete thirteen-case proof.

| Input | Sum | Input | Sum |
|---:|---:|---:|---:|
| 697 | 128 | 6001 | 512 |
| 1241 | 128 | 6953 | 512 |
| 1649 | 512 | 7913 | 128 |
| 3281 | 512 | 8249 | 1152 |
| 3961 | 128 | 8857 | 128 |
| 3977 | 128 | 9673 | 512 |
| 5321 | 128 | | |

[Complete composite proof](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H3.lean) · [Checker verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H3-verdict.json) · [Independent replay](verify_twist_blocks.py)

The [earlier calculation](EvenTwistSymbols.md) gives all 251 sums and the analytic implication. The four groups in the formal prime calculation and the formal proof that central-value nonvanishing implies the required Diophantine conclusion are separate obligations.

