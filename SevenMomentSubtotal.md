# Value sum in 225 residue classes

Across these 225 distinct classes modulo 240, the 21,145,944,687 exceptions sum to **1,188,234,596,680,418,908,845**. Each class uses the original predicate for integers that have no representation as a sum of distinct prime fourth powers. [Lean statement](SevenMomentSubtotal.lean)

| New residue | Exceptions | Sum of exceptions |
|---:|---:|---:|
| 88 | 3,034,186 | 5,338,559,870,425,888 |
| 233 | 3,034,188 | 5,338,561,766,792,844 |

Four disjoint windows certify the weighted count for the seven-prime row. The exact translation formula then gives the partner class 233 from class 88. The remaining 15 classes are still needed for the full value sum. The original count of 31,332,338,304 exceptions has a complete proof. [Window certificate](CrossWeight88Main.lean) [Earlier subtotal](CrossMomentSubtotal.md)
