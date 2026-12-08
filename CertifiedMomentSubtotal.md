# First moments for 187 residue classes

Consider the positive integers with no representation as a sum of distinct prime fourth powers. Across the 187 residue classes explicitly listed in the theorem, the sum of all such integers is **77,237,877,889,077,124,750**. The Lean proof starts from the representation predicate and includes every index above the finite calculation by the proven coverage of the tail. [Exact subtotal and residue list](ActualMomentSubtotal.lean)

For a class \(r\) modulo 240, write an integer as \(240q+r\). A bit in a finite word records whether the corresponding index is representable. For each binary position \(j\), a mask selects just those indices whose \(j\)-th digit is one. Summing the selected population counts with weights \(2^j\) gives the sum of the indices of all set bits. Subtracting this from the triangular sum below the cutoff yields the sum of missing indices, after accounting for the word's starting offset. [Index masks](IndexBitMask.lean) · [Weighted population count](WeightedPopulation.lean) · [Offset and tail proof](CertifiedIndexMoment.lean)

The subtotal uses 141 residue classes from 43 shared words and 46 more from words that combine several possible subset sizes. For each class, the value sum equals 240 times the missing-index sum plus the residue times the exact number of exceptions. The 187 classes contain 5,484,474,704 exceptions by the previously verified residue census. [Combined-word proof](MixedIndexMoment.lean) · [Unbounded cardinalities and value sums](ActualResidueValue.lean)

The independently computed value sum across all 240 classes is 2,386,687,627,650,683,993,061. The proof in this submission certifies the displayed 187-class subtotal. [Complete numerical table and independent reproduction](ExceptionFirstMoments.md)

