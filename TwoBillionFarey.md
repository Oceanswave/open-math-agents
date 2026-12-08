# Two billion Farey levels

An independent GMP replay verifies a common prefix of **2,286,455,625 binary digits** for every fixed point of Minkowski’s question-mark function in \((0,1/2)\). The calculation starts from the Lean-verified five-millionth Farey cell. A separate program checks the subsequent 64 jumps, their strict integer margins, all checkpoint heights, the terminal cell and the first differing binary digit of its rational endpoints. The published list of jump depths and the seed regenerate the calculation. [Checkpoints](search-2b-all-checkpoints.txt) · [Terminal metrics](search-2b-metrics.txt) · [Independent GMP checker](check_farey_jump_search.cpp)

## An explicit upper bound on the length of both signed covers

At **every cutoff \(Q\le 2^{1,143,227,810}\)**, each of the two signed covering tests for the original conjecture has a certificate with **at most 391 intervals**. This is a finite computer-assisted bound. The unbounded covering condition remains open. [Definition of the two tests](SignedFixedPointCovers.md)

Start with 16 rational drift intervals covering the part of \([5/12,3/7]\) outside the depth-18 Farey cell \([813/1934,1106/2631]\). The first six cover through its left endpoint and the remaining ten cover from its right endpoint. Their images and strict overlaps can be checked using small fractions. [Sixteen rational centers](drift-anchor-18.txt)

If the old cell is \([a/b,c/d]\) and a later one has endpoints \(l,r\), the strict jump condition says \(F(l)<a/b\) and \(c/d<F(r)\). Both cells belong to the same descending sequence of subdivisions. Adding the two drift intervals at \(l,r\) therefore covers everything outside the later cell. There are 123 verified jumps from depth 18 to five million and 64 more to two billion. [Lean proof of the drift interval step](DriftCoverJumps.lean) · [First 123 jumps](drift-jumps-to-5m.txt) · [Independent seed checker](check_drift_seed.cpp)

For the final cell write \(A/B<C/D\). Subtracting adjacent Farey columns gives two strictly exterior ancestors
\[
        l=(3A-C)/(3B-D),\qquad r=(C-2A)/(D-2B).
\]
Their denominators are positive, with integer base-two logarithms 1,143,227,810 and 1,143,227,812 respectively, and neither is a power of two. The determinant \(BC-AD=1\) gives maximum normalized distances \((3B-D)3/D\) and \((D-2B)/B\) from these witnesses over the whole final cell. Both are strictly below one. The verified enclosure places all lower fixed points strictly between the two witnesses, which lie in the seed. The endpoint signs and the intermediate value theorem give \(F(l)<l\) and \(r<F(r)\). Each witness supplies one signed interval containing the entire closed terminal cell. The interval count is \(16+2(123+64)+1=391\). [Verified terminal coefficients](search-2b-sides.txt) · [Integer witness checker](check_terminal_sides.cpp) · [Bracketing-sign theorem](SignedWitnessPair.lean)

## Reproduction

Run `python3 verify_two_billion_farey.py` for the small checks, including an independent replay from depth 18 through five million. Use `--replay` to rebuild both search stages and the independent two-billion-level checker. The independent large replay took 1,970 seconds and about 9.6 GiB of RAM. Its 1,995,000,000-bit extension and its final common prefix have SHA-256 digests in the script. The large raw files are reproducible from the checkpoint lists. [Reproduction script](verify_two_billion_farey.py)

