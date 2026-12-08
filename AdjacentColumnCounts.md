# Exact run counts in 224 residue classes

For the positive integers that are missing from the sums of distinct prime fourth powers, Lean now counts the starts of maximal consecutive runs in 224 of the 240 residue classes modulo 240. These classes contain exactly **1,851,809,829** starts. Including the proved lower bounds for the other 16 classes gives at least **2,589,515,403** starts altogether. Two full-range calculations give 2,840,984,453, a gap of 251,469,050 above the certified bound. [Aggregate theorem](AdjacentColumnCounts224.lean) · [Independent comparison](verify_adjacent_column_counts.py)

The proof counts a start when an exception has a representable predecessor. For a finite binary mask, proving that its population equals the entire current class’s exception count proves it includes every exception of that class. The predecessor mask then needs to be correct only on that finite range. This certifies three boundary classes. For eight other classes the proof compares all contributing prime-count cases in one dynamic-programming table. Ten more follow by extending the adjacent-band calculations. [One complete mask](OneCompleteRunMask.lean) · [Several contributing prime counts](AdjacentOptionMasks.lean) · [Joint calculation for 64 occupied primes](JointBoundary64Part0.lean)

The remaining classes are 81 through 88 and 226 through 233. Translation by 625 pairs them, so eight adjacent-column counts would settle all 16. [Translation theorem](ShiftedRunBoundaries.lean) · [Finite comparison by window](boundary-windows.tsv)

