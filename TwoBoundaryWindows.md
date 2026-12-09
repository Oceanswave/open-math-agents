# Exact exception runs in 238 residue classes

Exactly 85,883,403 runs of consecutive exceptions start at integers congruent to 86 modulo 240. Translation gives the same count for class 231. Adding these to the previously verified 236 classes gives 2,783,105,561 runs. Classes 87 and 232 remain for the global count. [Residue proof](AdjacentMaskRow86.lean) · [Subtotal](AdjacentColumnCounts238.lean)

The row-86 certificate partitions 1,417,710,524 possible indices into 11 disjoint windows. The last window contributes zero starts. Each mask equality is kernel-checked before the window totals are added. Both independent full-range tables agree with all 238 class counts. [Last window](RunSlice86x10.lean) · [Independent replay](verify_two_boundary_windows.py)
