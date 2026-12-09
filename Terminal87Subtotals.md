# The terminal interval of residue 87

Exactly **86,399,712** of the **87,066,394** integers $240k+87$ with $1,330,644,130\le k<1,417,710,524$ are sums of distinct prime fourth powers. The other **666,682** are missing. Together with the [early prefix](Early87Prefix.md), this gives **226,463,300** missing integers in residue 87.

The project checker accepted one reduction and all four subtotal proofs. The row index is the remainder of $k-1,330,644,130$ modulo 13.

| Remainders | Represented |
|---|---:|
| 0, 1, 2 | 19,964,902 |
| 3, 4, 5 | 19,949,951 |
| 6, 7, 8 | 19,928,777 |
| 9, 10, 11, 12 | 26,556,082 |
| **Total** | **86,399,712** |

The reduction splits a finite set by its remainder. Each proof reconstructs its subset-sum computations from a compact certificate. All sources and five kernel verdicts are in [the submission directory](terminal-87).

The independent program builds one quotient bitset for each possible cardinality of the selected primes above 5. For each of 2, 3 and 5 it accounts separately for whether its fourth power is present. Above 5, every prime fourth power is 1 modulo 240. Within this terminal range only two selections can give residue 87, either $2^4$ and 71 larger primes, or $3^4$ and 6 larger primes. The program combines the two bitsets and counts each of the 13 remainders. The output gives all four subtotals. [GMP source](terminal87_reference.cpp) · [Recorded run](terminal87-reference.log)

Run `c++ -O3 -std=c++17 terminal87_reference.cpp -lgmpxx -lgmp -o /tmp/terminal87` followed by `/tmp/terminal87`. The recorded run took 38 seconds and used approximately 3.4 GiB of RAM.
