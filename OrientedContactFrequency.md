# A fixed local extremum has no recurrent binary suffix

Suppose a fixed point \(x\) of Minkowski's question-mark function lies strictly between 0 and \(1/2\), and its displacement has a local extremum there. **Every suffix of the binary expansion of \(x\) starts with a word that occurs only finitely many times in the expansion.** More precisely, there is an integer \(C_x\) such that the prefix of the suffix starting at \(T\) of length \(400(T+C_x+3)\) has only finitely many occurrences, for every \(T\). This applies at a local maximum or a local minimum. [Theorem](OrientedContactFrequency.lean)

At a local maximum the zero frequency converges uniformly over block positions to the same irrational number \(\alpha\) for every such maximum. At a local minimum the zero frequency converges in the same sense to \(1-\alpha\). The proof uses symmetry about \(1/2\), which interchanges zeros and ones, and establishes the maximum result for any interior nondyadic fixed local maximum. [Reflection and frequencies](OrientedContactFrequency.lean) · [Certified enclosure of \(\alpha\)](TraceSlopeEnclosure.lean)

The proof of finite occurrence gives a restriction on how early balance can begin. There is a \(C_x\) such that whenever the tail from \(T\) has all the required zero counts through lengths strictly below \(L\), one must have
\[
                          L\le 400(T+C_x+3).
\]
Otherwise a block starting at \(T\) of length \(400(T+C_x+3)\) would agree with a rotation word for some intercept. The finite Sturmian repetition theorem would give two equal subblocks long enough to contradict the bad approximability of \(x\). Thus there is a factor inside that block with a forbidden count. Eventual balance at its particular length prevents it from occurring arbitrarily far to the right. [Mechanical windows and the repetition bound](MechanicalWindowObstruction.lean) · [Cutoff inequality and transient factors](TransientContactFactors.lean)

This gives a precise way to rule out a fixed local extremum by proving sufficiently early balance along an infinite sequence of lengths. That estimate and the exclusion of reversed edges for the original fixed-point question remain open in Lean. An independent finite check compares the count test with existence of an intercept and checks the complement identity on 8,188 test cases. [Verifier](verify_oriented_contact_windows.py)

