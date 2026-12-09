# The complete finite character-sum proof

The project checker accepted proofs for the last 32 prime twists in groups of 17 and 15. Together with the first 206 primes and the thirteen semiprimes, this closes every leaf of the finite arithmetic reduction. The proof covers all 251 squarefree parameters in the project’s even Tunnell filter. Its separate analytic step asks why a nonzero character sum implies that the corresponding rational curve has finitely many rational points. [Arithmetic reduction](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.lean) · [17-prime verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H4.R1.H1-verdict.json) · [15-prime verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H4.R1.H2-verdict.json)

The prime certificates evaluate 586,668 terms in 4,701 blocks and recover their full sums by reflection. The composite certificates evaluate 67,773 terms in 535 blocks. A separate implementation replays every block using continued-fraction paths and a table of quadratic residues. [Prime replay](verify_reflected_group.py) · [Composite replay](verify_twist_blocks.py)

There is an exact cross-check on the **values** for all 251 inputs. Let $A_b$ count signed integer solutions of $4x^2+y^2+32z^2=b$, and $B_b$ count those of $4x^2+y^2+8z^2=b$. If $C_b$ is the normalized character sum, every row satisfies

$$2 C_b=(2 A_b-B_b)^2.$$

For example, $b=41$ gives $(A_b,B_b,C_b)=(8,8,32)$, while $b=73$ gives $(12,32,32)$. The imbalance changes sign and its square agrees in both cases. Lean certifies the two ternary counts and the square identity in every row of the joint table. The project leaf proofs establish the individual character sums. This is a finite identity over the listed parameters. [Joint table and kernel proof](TwistThetaTable.lean) · [Independent three-way replay](verify_complete_twist_values.py)

