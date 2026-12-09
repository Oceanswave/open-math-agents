# Twelve checked files settle the nineteen-class count

Exactly **12,307,990,804** missing positive integers lie in the following nineteen classes modulo 240, up to the largest exception 340,250,525,752. Three current single-file proofs received fresh project-checker acceptances. Together with the previously checked files they give a proof tree with three reductions and nine terminal proofs. The [file index](nineteen-closure/index.json) identifies every source and verdict.

| Residue classes | Missing integers |
|---|---:|
| 81, 82, 83, 226, 227, 228 | 5,355,089,088 |
| 84, 85, 229, 230 | 4,339,198,294 |
| 86, 87, 231, 232 | 2,605,387,726 |
| 88, 89, 153, 233, 234 | 8,315,696 |
| **Total** | **12,307,990,804** |

In the third row, class 86 contributes 1,076,230,561 and class 231 contributes 1,076,230,563. Class 87 contributes 226,463,300 and class 232 contributes two more. The terminal quotient count for class 87 uses four independently checked subtotals. [Terminal class-87 proof](Terminal87Subtotals.md)

The checker certificates and an independent GMP computation agree on all nineteen counts. Replaying the compressed GMP census also recovers the full **31,332,338,304** missing positive integers over all 240 classes. [Independent replay](verify_nineteen_residues.py) · [Complete theorem](NoeVerified.lean)
