# Exactly 2,840,984,453 maximal runs of exceptions

Among the integers that cannot be represented as a sum of fourth powers of distinct primes, exactly **2,840,984,453** begin a maximal consecutive run. There are **28,491,353,851** pairs (n,n+1) for which both integers are exceptions. These counts partition the 31,332,338,304 exceptions into run ends and elements followed by another exception. [Global counts](AdjacentColumnCounts240.lean) · [Run-start and endpoint identities](RunBoundaryTotals.lean)

The last two residue classes are 87 and 232 modulo 240. Each contributes 28,939,446 starts. The residue-87 proof covers 1,417,710,524 indices in eleven disjoint windows. Translation by 625 supplies the other count. Adding both classes to the preceding subtotal of 2,783,105,561 proves the exact total. [Residue 87](AdjacentMaskRow87.lean) · [Final window](RunSlice87x10.lean) · [Independent table and window replay](verify_all_exception_runs.py)

The sum of all final elements of runs exceeds the sum of all initial elements by 28,491,353,851. For a run of length r, the final element exceeds the initial element by r−1. The formal proof counts the same differences by shifting each consecutive pair one place. [Endpoint proof](RunBoundaryTotals.lean)

