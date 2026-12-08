# Value sum in 223 residue classes

Across these 223 distinct classes modulo 240, the 21,139,876,313 exceptions sum to **1,188,223,919,558,781,690,113**. Each class uses the original predicate for integers that have no representation as a sum of distinct prime fourth powers. [Lean statement](CrossMomentSubtotal.lean)

| New residue | Exceptions | Sum of exceptions |
|---:|---:|---:|
| 78 | 636,636,358 | 48,695,089,637,105,331,924 |
| 81 | 820,736,525 | 80,916,445,086,624,724,365 |
| 82 | 890,916,797 | 95,341,580,601,264,278,474 |
| 83 | 965,891,219 | 112,059,555,861,635,543,497 |
| 223 | 636,636,360 | 48,695,090,035,003,056,360 |
| 226 | 820,736,527 | 80,916,445,599,585,053,182 |
| 227 | 890,916,799 | 95,341,581,158,087,277,293 |
| 228 | 965,891,221 | 112,059,556,465,317,556,068 |

The cross-row certificates count and sum set bits in disjoint subintervals. For residue 83 the certified total and the first three counts establish that every position in the last subinterval is present. Its index sum is triangular. The remaining 17 classes are still needed for the full value sum. The original count of 31,332,338,304 exceptions has a complete proof. [Full-window lemma](FullWindowMoment.lean) [Earlier subtotal](ExpandedMomentSubtotal.md)
