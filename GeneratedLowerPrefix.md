# A self-contained proof of the 11,432,464-digit cell

The project checker accepted the [82,277-byte Lean submission](project-orbit-window/oeis-a048820.R1.H3.R8.H1.R1.H1.R2.H2.lean). It proves that all fixed points of the Minkowski question-mark function in the open lower half belong to one closed dyadic interval of width $2^{-11,432,464}$. The [checker verdict](project-orbit-window/oeis-a048820.R1.H3.R8.H1.R1.H1.R2.H2-verdict.json) records the target and the axiom audit.

The certificate starts at a verified pair of adjacent Farey fractions at row 174. Given a pair $a/b<c/d$ with dyadic index $j$ and scale $m$, a jump of length $h$ computes the new index by dividing $2^hma$ by $b$. Its final $h$ digits specify a product of left and right Stern–Brocot matrices. Two strict integer inequalities certify that both old fractions lie inside the new dyadic interval. Induction gives a unique cell that can contain a lower fixed point. The proof includes the jump lengths. It derives the successive binary words during kernel checking.

[The packing theorem](PackedMatrixArithmetic.lean) uses radix $2^{129}$ to compute four matrix entries in two integer products and one addition. [The 128-bit word theorem](PackedFareyBlocks.lean) verifies the eight-bit table and the four doubling steps. [The general fixed-point theorem](GeneratedLowerPrefix.lean) connects a checked schedule to the actual fixed points.

The [independent GMP replay](verify_generated_prefix.py) reads the schedule from the submitted Lean source, checks both inequalities at each jump with ordinary matrices, compares all five final integers with the previously archived row 10,000,000, and hashes the complete dyadic address. Its SHA-256 is `5075ce44aad0dcc90dae7dfa5eeb8778ba0738de27c1e4541ceca55e077bfa9e`.

The [20-million-row proof](TwentyMillionOrderedFrontier.md) gives a narrower interval. This submission closes the finite step in the project reduction. Uniqueness throughout the lower half remains open.

