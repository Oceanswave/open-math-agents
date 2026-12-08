# How many separate runs of exceptions occur in A121571?

Two independent integer calculations find **2,840,984,453 maximal runs** among the 31,332,338,304 exceptions. Lean proves that there must be **at least 2,504,692,268** runs. The exact run count currently has computational verification. [Lean lower bound](RunStartVariation.lean) · [All 240 residue counts](fourth-run-columns.tsv)

Each run starts at an integer `n` with no representation as a sum of distinct prime fourth powers, while `n−1` has a representation. Zero has the empty-set representation. If `cᵣ` is the number of exceptions congruent to `r` modulo 240, at most `cᵣ₋₁` exceptions in class `r` can have an exceptional predecessor. Summing the positive parts of `cᵣ−cᵣ₋₁` gives the formal lower bound. The argument includes the transition from residue 239 to residue zero.

For the exact count, the [GMP program](fourth_exception_runs.cpp) subtracts the preceding column's exception bits from each column. Its cardinality rows start at the least possible sum for that number of large primes. A [second program](fourth_run_words.cpp) keeps unshifted arrays of 64-bit words, traverses the columns in reverse and counts common exceptional neighbors. The full calculations agreed byte for byte on the number of exceptions, run starts and run ends in each residue class. The difference between adjacent column populations independently checks the signed difference of their start and end counts.

Run `python3 verify_run_variation.py` to compare the two implementations with direct enumeration through two million, including every residue boundary. Use `--full` to repeat both computations through the proved global upper bound of 340,250,525,752. [Replay script](verify_run_variation.py)

