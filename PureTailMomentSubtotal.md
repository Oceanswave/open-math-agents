# Value sum in 229 residue classes

Across these 229 distinct classes modulo 240, the 24,043,779,559 exceptions sum to **1,440,888,896,091,819,995,357**. Each class uses the original predicate for integers that have no representation as a sum of distinct prime fourth powers. [Lean statement](PureTailMomentSubtotal.lean)

| New residue | Exceptions | Sum of exceptions |
|---:|---:|---:|
| 79 | 693,809,638 | 57,830,445,498,590,220,442 |
| 80 | 755,107,796 | 68,496,703,754,323,624,000 |
| 224 | 693,809,640 | 57,830,445,932,221,244,880 |
| 225 | 755,107,798 | 68,496,704,226,265,997,190 |

For each of two prime-selection rows, three disjoint windows determine the population of the fourth. The certified population fills that entire fourth window, fixing its weighted sum. The remaining 11 classes are still needed for the full value sum. The original count of 31,332,338,304 exceptions has a complete proof. [Window certificate](SaturatedSoloMoment.lean) [Earlier subtotal](SevenMomentSubtotal.md)
