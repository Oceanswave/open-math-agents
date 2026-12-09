# Noe's conjecture for fourth powers

The theorem `FourthKernel.noe` proves that 340250525752 is the largest positive integer which has no representation as a sum of distinct prime fourth powers, and that the number of positive integers without such a representation is 31332338304. The three inputs are the boundary, the infinite upper bound and the finite count. The new finite-count proof is `FourthKernel.full_count`.

The boundary and upper-bound sources come from [@maaaakks, PR 46159](https://github.com/lefttosolve2/open-math-agents/pull/46159) and [@psufka, PR 118096](https://github.com/lefttosolve2/open-math-agents/pull/118096). They are reproduced with distinct final theorem names. The original statement and reduction sources retain their credits. The statement file contains the project's placeholder theorem. The verified theorem uses its type. The kernel axiom audit is reproduced in `axioms.txt`.

## Rebuild

Use [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and `leanprover/lean4:v4.33.1`. Run `lake exe cache get` inside that checkout. Extract this archive into a separate directory, then run `bash verify.sh /absolute/path/to/formal-conjectures` from the extracted directory. This checks all 1,249 source modules in dependency order. The full numerical proof requires substantial memory and several hours of computation. Rerunning the same command after interruption resumes with previously produced modules. To begin a fresh check, extract a fresh copy.

The build uses only Lean source and the dependencies of the pinned checkout. `sha256.txt` lists SHA-256 digests for each bundled Lean source. Read `NoeVerified.lean` for the final composition, `ClosedCount.lean` for the assembly of the finite count, and `ActualThirteen.lean` for the last computational interval.


## Project-format proof files

The [project-checks directory](project-checks) contains the original statement, 24 reductions and 57 terminal proofs. [Compose.lean](project-checks/Compose.lean) applies the reductions to the 57 leaf statements and yields the exact type of the original theorem. The unconditional proof is [NoeVerified.lean](NoeVerified.lean).

The [manifest](project-checks/manifest.json) gives SHA-256 digests, Git blob identifiers, available local checker verdicts, and submission links. Of the 81 proof and reduction files, four were already on upstream main at the recorded revision, 16 had been submitted, and 61 had passed the local project checker while awaiting their parent reductions upstream.

To replay the individual checks, check out open-math-agents at the manifest’s `checker_commit` and prepare the formal-conjectures checkout described above. Run the following command from the archive root. It opens a temporary project, runs the project’s checker on each file, and type-checks the composition.

```sh
python3 project-checks/recheck.py /path/to/open-math-agents /path/to/formal-conjectures
```

Individual checks can be replayed by adding `--only` followed by a path from the manifest.

A fresh pinned project checkout replayed all 81 checker submissions and type-checked the composition. The independent run accepted 24 reductions and 57 terminal proofs. [Full output](project-checks/independent-replay.log) · [Replay receipt](project-checks/independent-replay.json)

## The two largest exceptions

The largest missing numbers are **340,250,525,752** and **340,250,525,127**. For residues 78 through 94 modulo 240 in the finite range, adding or removing the prime 5 pairs representations at distance 625. [Pairing theorem](TailPairing.lean)

The 624 integers strictly between the two exceptions each have an explicit set of distinct primes. Lean verifies primality and the exact fourth-power sum for every set. Combining these sets with the existing upper bound proves the two-largest statement. [Certificates and theorem](LargestTwoExceptions.lean)

A separate implementation using GMP shifts each row by its minimum attainable sum at that cardinality. It reproduced all 324,720 per-chunk counts. The TSV columns are the residue modulo 240, chunk index, number of integers, and number missing. Each chunk covers up to 1,048,576 consecutive quotients within its residue. [GMP source](finite-replay/independent_fourth_sums.cpp) · [Compressed chunk counts](finite-replay/chunk-counts.tsv.gz) · [Replay result](finite-replay/result.json)

Run the following commands from the archive root with a C++20 compiler and GMP. The full numerical replay used about 11 GiB of memory.

```sh
c++ -O2 -std=c++20 finite-replay/independent_fourth_sums.cpp -lgmpxx -lgmp -o /tmp/a121571-fourth-sums
/tmp/a121571-fourth-sums 340250525752 /tmp/a121571-chunks.tsv
gzip -dc finite-replay/chunk-counts.tsv.gz | cmp - /tmp/a121571-chunks.tsv
```

## Linked project proof

The closed theorem `NoeProject.checked` applies the 24 project reductions to all 57 terminal proofs. Each terminal theorem has a distinct name. For 22 leaves the replay imports the modular arithmetic certificates and reuses the matching proof text from the project file. The source manifest records the exact proof slices and identifies all 149 arithmetic dependencies. Lean checked the resulting theorem against the original problem statement and reported the axioms `propext`, `Classical.choice` and `Quot.sound`. [Final theorem](project-checks/NoeComplete.lean) · [Replay log](project-checks/linked-project-replay.log) · [Receipt](project-checks/linked-project-replay.json)

To rebuild from the archived sources, run the following from this repository. The middle argument is the pinned Formal Conjectures checkout with its Lake dependencies installed.

```sh
python3 project-checks/link_project_tree.py project-checks /path/to/formal-conjectures /tmp/a121571-linked
```

## Exact counts by residue and parity

Among the 31,332,338,304 positive exceptions, **15,679,813,863 are even and 15,652,524,441 are odd**. Residue 230 modulo 240 accounts for the most exceptions (1,123,960,585), and residue 10 for the fewest (336,307). Lean proves the complete table for unbounded positive integers and for any user-selected group of residues. The independent GMP chunk counts give the same 240 entries. [Table](fourth-power-residue-counts.tsv) · [Theorems](PrimeFourthResidueCensus.lean) · [Independent table check](verify_residue_census.py)

## Translations between 53 pairs of residue classes

On residues 109 through 144, representability is invariant under addition of 544. On residues 78 through 94 it is invariant under addition of 625. In each paired target column the first two entries are additional exceptions, and every later exception is the translate of a source exception. [Proof and exact check](PrimeFourthTranslations.md)

## Sum of all exceptions

Two independent full-range computations give 2,386,687,627,650,683,993,061. Lean checks the tabulated totals and proves 53 first-moment identities from the representation predicate. [Totals, identities and reproduction](ExceptionFirstMoments.md)

## Verified sum across 187 residue classes

The 5,484,474,704 exceptions in these classes sum to 77,237,877,889,077,124,750. Lean derives the subtotal from the representation predicate. [Exact residue list, proof, and computational method](CertifiedMomentSubtotal.md)

## Verified sum across 215 residue classes

The 14,511,514,507 exceptions in these classes sum to 514,198,575,114,158,868,950. [Residue list and Lean proof](ExpandedMomentSubtotal.md)

## Verified sum across 223 residue classes

The 21,139,876,313 exceptions in these classes sum to 1,188,223,919,558,781,690,113. [Residue list and Lean proof](CrossMomentSubtotal.md)

## Verified sum across 225 residue classes

The 21,145,944,687 exceptions in these classes sum to 1,188,234,596,680,418,908,845. [Residue list and Lean proof](SevenMomentSubtotal.md)

## Verified sum across 229 residue classes

The 24,043,779,559 exceptions in these classes sum to 1,440,888,896,091,819,995,357. [Residue list and Lean proof](PureTailMomentSubtotal.md)

## Verified sum across 231 residue classes

The 26,135,056,685 exceptions in these classes sum to 1,703,608,210,980,044,368,841. [Residue list and Lean proof](Residue84MomentSubtotal.md)

## Verified sum across 232 residue classes

The 26,382,912,354 exceptions in these classes sum to 1,711,808,088,718,738,422,791. [Residue list and Lean proof](Residue150MomentSubtotal.md)

## Verified sum across 233 residue classes

The 26,385,946,480 exceptions in these classes sum to 1,711,813,421,132,557,079,383. [Residue list and Lean proof](Residue152MomentSubtotal.md)

## Verified sum across 234 residue classes

The 26,479,029,410 exceptions in these classes sum to 1,714,598,945,446,916,089,493. [Residue list and Lean proof](Residue151MomentSubtotal.md)

## Verified sum across 236 residue classes

The 28,726,950,578 exceptions in these classes sum to 2,020,100,515,757,606,804,718. [Residue list and Lean proof](Residue85MomentSubtotal.md)

## Verified sum across 238 residue classes

The 30,879,411,702 exceptions in these classes sum to 2,333,952,588,781,235,549,417. [Residue list and Lean proof](Residue86MomentSubtotal.md)

## Verified sum across 240 residue classes

The 31,332,338,304 exceptions in these classes sum to 2,386,687,627,650,683,993,061. [Residue list and Lean proof](Residue87MomentSubtotal.md)

## Exact sum of every exception to representation by distinct prime fourth powers

Lean proves that the finite set of all nonrepresentable integers has 31,332,338,304 elements, with sum 2,386,687,627,650,683,993,061. [Statement and proof](ExactExceptionValueSum.md)

## Three longest missing intervals

The longest consecutive exception run has 167,272 elements and occurs exactly three times. [Intervals and proofs](ExactLongestExceptionRuns.md)

## All runs of at least 20,000 consecutive exceptions

Exactly 23 maximal intervals qualify, with lengths from 23,996 to 167,272. [List and boundary proofs](AllLongExceptionRuns.md)

## Run counts for the full sequence

A certified lower bound of 2,504,692,268 and two matching independent counts of 2,840,984,453 runs. [Proof and boundary computations](ExceptionRunCount.md)

## Certified run counts in 122 classes

The 122 classes contribute exactly 60,263,957 starts. Combining these counts with the rises in the other classes proves a global lower bound of 2,520,521,473. [Proof and table](VerifiedRunColumns.md)

## Exception runs in 203 residue classes

Lean proves 1,170,113,040 starts in these classes and at least 2,540,711,866 globally. [Proof and comparison](PureColumnCounts.md)

## Exception runs in 224 residue classes

Lean proves 1,851,809,829 starts in these classes and at least 2,589,515,403 globally. [Proof and comparison](AdjacentColumnCounts.md)

## Exception runs in 236 residue classes

Lean proves exact counts totaling 2,611,338,755 exception runs in 236 residue classes. Four classes remain. [Proofs and cross-checks](VerifiedBoundaryWindows.md)

## Exception runs in 238 residue classes

Lean proves exact counts for 238 residue classes, totaling 2,783,105,561 exception runs. Classes 87 and 232 remain. [Proofs and cross-checks](TwoBoundaryWindows.md)

## Exception runs in 240 residue classes

Lean proves that the exceptions form exactly 2,840,984,453 maximal consecutive runs. All 240 residue classes are certified. [Proofs and cross-checks](AllExceptionRunCounts.md)

## Two direct count proofs

The project checker accepted the first two subtotals in the original count reduction. Together they cover 213 classes and 17,644,828,454 missing positive integers. [Proofs and checker receipts](DirectCountSubtotals.md)

The checker accepted the exact count for the first 1,330,644,130 integers congruent to 87 modulo 240. [Proof and independent replay](Early87Prefix.md)

Five residue classes contribute exactly 8,315,696 missing integers. [Single-file proof and independent replay](FiveResidueSubtotal.md)

The project checker accepted all four terminal residue-87 subtotals. [Five verdicts, independent calculation and replay instructions](Terminal87Subtotals.md)

[Twelve checked files close the 19-class subtotal of 12,307,990,804](NineteenResidueClosure.md)

[Compressed replay of all 26 plans and thirteen terminal populations](CompressedTerminalTraces.md)
