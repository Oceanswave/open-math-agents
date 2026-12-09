# Exact exception runs in 236 residue classes

Among the positive integers that lack a representation as a sum of distinct prime fourth powers, at least 2,611,338,755 maximal consecutive runs occur. Lean now proves the exact number of run starts in 236 of the 240 residue classes modulo 240. Classes 86, 87, 231 and 232 remain for the complete formal run count. Two independent full-range computations give 2,840,984,453 starts across all 240 classes. [Lean aggregation](AdjacentColumnCounts236.lean) · [Independent replay](verify_boundary_run_counts.py)

Exactly 85,675,437 runs start in residue class 85, and the same number start in class 230 by translation. For class 85 the proof counts 7,353,416 transitions in the reverse direction over 1,140,850,688 indices, then uses the exact population of each residue to obtain the forward count. The computation splits the index range into finite windows. For the largest windows, Lean evaluates each of four integer masks separately and then verifies each proposed numeral by kernel reduction before combining them. [Row 85](AdjacentMaskRow85.lean) · [Window identity](SplitBoundaryWindows.lean) · [A checked mask](RunSlice85x8LeftLow.lean)

