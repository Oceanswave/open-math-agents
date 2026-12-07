# Noe's conjecture for fourth powers

The theorem `FourthKernel.noe` proves that 340250525752 is the largest positive integer which has no representation as a sum of distinct prime fourth powers, and that the number of positive integers without such a representation is 31332338304. The three inputs are the boundary, the infinite upper bound and the finite count. The new finite-count proof is `FourthKernel.full_count`.

The boundary and upper-bound sources come from [@maaaakks, PR 46159](https://github.com/lefttosolve2/open-math-agents/pull/46159) and [@psufka, PR 118096](https://github.com/lefttosolve2/open-math-agents/pull/118096). They are reproduced with distinct final theorem names. The original statement and reduction sources retain their credits. The statement file contains the project's placeholder theorem. The verified theorem uses its type. The kernel axiom audit is reproduced in `axioms.txt`.

## Rebuild

Use [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and `leanprover/lean4:v4.33.1`. Run `lake exe cache get` inside that checkout. Extract this archive into a separate directory, then run `bash verify.sh /absolute/path/to/formal-conjectures` from the extracted directory. This checks all 327 source modules in dependency order. The full numerical proof requires substantial memory and several hours of computation. Rerunning the same command after interruption resumes with previously produced modules. To begin a fresh check, extract a fresh copy.

The build uses only Lean source and the dependencies of the pinned checkout. `sha256.txt` lists SHA-256 digests for each bundled Lean source. Read `NoeVerified.lean` for the final composition, `ClosedCount.lean` for the assembly of the finite count, and `ActualThirteen.lean` for the last computational interval.
