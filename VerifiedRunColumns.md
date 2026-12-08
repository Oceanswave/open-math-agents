# Exception runs in 122 residue classes

The fourth-power exceptions begin at least **2,520,521,473 maximal consecutive runs**. Lean determines the exact number of starts in 122 of the 240 residue classes. Together these classes supply 60,263,957 starts.

For each certified class the calculation forms indicator words for the exceptions in that class and in the preceding class. It checks their populations against the previously proved global counts for those classes. This establishes completeness even though the words have finite length. The bit intersection with the complement of the predecessor marks precisely the starts of runs. At residue zero the predecessor word shifts one position to account for wraparound.

The other 118 classes contribute at least the positive rises in their exception counts. Summing the two contributions raises the formal lower bound by 15,829,205. Two independent full-range computations agree on an exact total of 2,840,984,453 starts. Formalizing all 240 individual counts remains open.

[Lean aggregation](VerifiedRunColumns.lean) · [Certificate theorem](RunBoundaryCertificate.lean) · [Independent comparison](verify_certified_run_columns.py) · [Full table](fourth-run-columns.tsv)

