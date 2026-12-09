# Five residue classes account for 8,315,696 missing integers

The project checker accepted one Lean proof of this subtotal for the positive integers up to 340,250,525,752 that lack a representation as a sum of fourth powers of distinct primes. Each count agrees with a separate subset-sum computation. [Project proof](five-residues/oeis-a121571.R1.H3.R1.H3.R2.H4.lean) · [Checker verdict](five-residues/oeis-a121571.R1.H3.R1.H3.R2.H4-verdict.json) · [Independent replay](verify_five_residue_subtotal.py)

| Residue modulo 240 | Missing integers |
|---|---:|
| 88 | 3,034,186 |
| 89 | 749,106 |
| 153 | 749,108 |
| 233 | 3,034,188 |
| 234 | 749,108 |
| **Total** | **8,315,696** |

The checker used one Lean elaboration thread. Its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The [complete theorem](NoeVerified.lean) combines the counts over all 240 residue classes.
