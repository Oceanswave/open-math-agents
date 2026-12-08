# Counting the starts of consecutive exception runs

Lean now certifies **203 of the 240 residue-class counts** for the positive integers that cannot be written as sums of distinct prime fourth powers. In those classes exactly **1,170,113,040** exceptions start a maximal consecutive run. After including the lower bounds on the other 37 classes, at least **2,540,711,866** runs start globally. [Aggregate theorem](PureColumnCounts59.lean)

To count starts at residue $r+1$, compare the exception indices in two adjacent columns. If $E_r$ contains the indices $j$ for which $240j+r$ is an exception, the number of starts in the next column is $|E_{r+1}\\setminus E_r|$. Subtracting the two column populations gives the equivalent formula $|E_{r+1}\\setminus E_r|=|E_{r+1}|-|E_r|+|E_r\\setminus E_{r+1}|$. The last term counts indices that gain a representation when moving to the next column. [Set identities and translations](ShiftedRunBoundaries.lean)

For 81 additional columns, those gains can occur only where the finite ranges of two dynamic-programming rows overlap. Within that interval a single bit comparison counts them exactly. The proof also handles rows where the interval of potential exceptions becomes shorter than in the previous column. [Overlap theorem](OverlappingRunBands.lean) · [Padding shorter columns](PaddedRunBands.lean) · [One of the 81 new counts](PureRunBoundary59.lean)

Two independent full-range computations still give **2,840,984,453** runs. The gap between that figure and the certified lower bound is **300,272,587**. [Independent comparison](verify_pure_column_counts.py) · [Full residue table](fourth-run-columns.tsv)

