# The three longest runs of exceptions

The longest run of consecutive positive integers that cannot be written as sums of distinct prime fourth powers has length **167,272**. It occurs exactly three times. All endpoints below are included.

| First missing value | Last missing value |
|---:|---:|
| 540,009 | 707,280 |
| 1,463,530 | 1,630,801 |
| 2,414,170 | 2,581,441 |

Every interval of 167,273 consecutive natural numbers contains a representable number. Consequently both integers adjoining each displayed run are representable. [Sharp length](LongestExceptionRun.lean) · [Complete classification](ExactLongestExceptionRuns.lean)

The first large gap lies between the sum of the fourth powers of the primes below 29, which is 540,008, and the fourth power of 29, which is 707,281. Adding a new prime gives two families of subset sums, the original family and its translate by the new fourth power. The proof tracks candidate empty intervals through those two families. The 79 primes through 401 suffice to cover the range up to the largest known exception. The classification intersects the resulting candidates with that range, then verifies the three survivors using only primes below 41. [Independent integer replay](verify_longest_exception_runs.py)

