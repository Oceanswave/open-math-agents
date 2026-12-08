# All runs of 20,000 or more exceptions

Exactly 23 maximal intervals of at least 20,000 consecutive integers contain no sum of distinct prime fourth powers. They have four lengths.

| Length | Number of runs |
| ---: | ---: |
| 167,272 | 3 |
| 53,031 | 1 |
| 37,195 | 17 |
| 23,996 | 2 |

The unique second-longest interval runs from 3,365,770 through 3,418,800 inclusive. The last qualifying interval ends at 7,661,765. Every subsequent interval of 20,000 consecutive integers contains a representable number. [Classification and boundary proofs](AllLongExceptionRuns.lean)

| First exception | Last exception | Length |
| ---: | ---: | ---: |
| 46,326 | 83,520 | 37,195 |
| 176,647 | 213,841 | 37,195 |
| 326,167 | 363,361 | 37,195 |
| 456,488 | 493,682 | 37,195 |
| 540,009 | 707,280 | 167,272 |
| 753,607 | 790,801 | 37,195 |
| 883,928 | 921,122 | 37,195 |
| 1,249,688 | 1,286,882 | 37,195 |
| 1,380,009 | 1,417,203 | 37,195 |
| 1,463,530 | 1,630,801 | 167,272 |
| 1,677,128 | 1,714,322 | 37,195 |
| 1,807,449 | 1,844,643 | 37,195 |
| 2,200,328 | 2,237,522 | 37,195 |
| 2,330,649 | 2,367,843 | 37,195 |
| 2,414,170 | 2,581,441 | 167,272 |
| 2,627,768 | 2,664,962 | 37,195 |
| 2,758,089 | 2,795,283 | 37,195 |
| 3,365,770 | 3,418,800 | 53,031 |
| 3,465,127 | 3,502,321 | 37,195 |
| 4,075,449 | 4,112,643 | 37,195 |
| 4,302,729 | 4,339,923 | 37,195 |
| 7,507,449 | 7,531,444 | 23,996 |
| 7,637,770 | 7,661,765 | 23,996 |

The calculation represents the possible start positions of an empty window by disjoint intervals. On adjoining a prime, it intersects the starts that miss every old subset sum with the starts that miss all the translates by that prime’s fourth power. Lean proves the equivalence for any list of distinct primes and any positive window length. Applying it to the primes through 401 and the existing upper bound leaves the displayed list. The neighboring integers at both ends of every listed run are representable. [General recursion](ExceptionBandEquivalence.lean) · [Exact finite table](TwentyThousandBandTable.lean) · [Independent replay](verify_long_exception_bands.py)
