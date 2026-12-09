# How often does the residue 87 occur before 319,354,591,048?

For integers of the form \(240k+87\) with \(0\le k<1,330,644,130\), exactly **225,796,618** lack a representation as a sum of distinct prime fourth powers. The other **1,104,847,512** have at least one representation. The project checker accepted a single Lean file for this step, using `propext`, `Classical.choice`, and `Quot.sound`. [Lean proof](early-87/oeis-a121571.R1.H3.R1.H3.R2.H3.R1.H2.lean) · [Project checker verdict](early-87/oeis-a121571.R1.H3.R1.H3.R2.H3.R1.H2-verdict.json)

An independent integer calculation gives the same result. Each prime \(p\ge7\) has \(p^4\equiv1\pmod{240}\). Enumerating the possible contributions from 2, 3, and 5 and checking the smallest possible sum for each cardinality leaves precisely two cases. A representation uses either \(2^4\) and 71 larger primes, or \(3^4\) and six larger primes. The replay computes both bitsets and counts their union. [Replay source](early-87/early87_reference.cpp) · [Recorded output](early-87/early87-replay.log)

Run the following commands from the root of the archive with a C++17 compiler and GMP. The recorded run used about 2.7 GiB of memory.

```sh
c++ -O3 -std=c++17 early-87/early87_reference.cpp -lgmpxx -lgmp -o /tmp/early87_reference
/tmp/early87_reference
```

The [full A121571 theorem](NoeVerified.lean) gives **31,332,338,304** missing positive integers over all residue classes.
