# Sum of the exceptions in OEIS A121571

The 31,332,338,304 positive integers that cannot be written as sums of distinct prime fourth powers add to **2,386,687,627,650,683,993,061**. The even exceptions contribute 1,193,998,633,316,701,066,704 and the odd exceptions contribute 1,192,688,994,333,982,926,357. The previously proved largest exception is 340,250,525,752. [Complete table of 240 residue classes](fourth-exception-moments.tsv)

Two independent full-range programs produced the same count and sum of indices in every residue class modulo 240. One uses GMP and builds tables measured from the smallest sum at each subset size. It sums missing indices directly from machine-word bit masks. The second program uses its own word-array subset sums with unshifted origins. It sums the indices of represented entries using a byte lookup, then subtracts from the full column. Both also reproduced all previously published chunk counts. [GMP implementation](fourth_sum_moments.cpp) · [Word-array implementation](fourth_moment_words.cpp) · [Reproduction script](verify_exception_moments.py)

Lean checks all arithmetic totals in the table and proves 53 first-moment identities directly from the original representation predicate. If one column is obtained by shifting the indices of another upward by two and adjoining zero and one, its index sum increases by twice the source population plus one. In actual values, the increase equals the translation (544 or 625) times the source population, plus the two new exceptions in the target column. The full-range bitset evaluation of the first moments was performed by the two programs. [Unconditional moment identities](ExceptionFirstMoments.lean) · [Lean table checks](ExceptionMomentTable.lean)

Run `python3 verify_exception_moments.py --replay` to rebuild both programs, regenerate the 240 rows and compare every value. The larger run used about 13 GiB of memory.

