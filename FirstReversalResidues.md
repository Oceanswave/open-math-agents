# Where a first reversed Farey edge can occur

Let $F$ be Minkowski’s question-mark function. Lean proves that an extra fixed point forces at least one of the following events.

* Some reduced rational $p/q$ in $(5/12,3/7)$ with $q>2^{11,432,737}$ satisfies $q^2|F(p/q)-p/q|<49/400$.
* The first row with a reversed edge has a witness of age four. In the forward orientation its parent index is 544 modulo 8192 or 1056 modulo 2048. In the reverse orientation the residues are 7647 modulo 8192 and 991 modulo 2048, respectively.

The parent index counts cells starting from zero in the full Farey row. Age counts successive subdivisions adjacent to the endpoint born at the start of this part of the path. A reversed edge has positive displacement at its left endpoint and negative displacement at its right endpoint. See the exact predicates and the disjunction in [FirstReversalResidues.lean](FirstReversalResidues.lean).

For the second conclusion the proof assumes the rational displacement floor holds throughout the local chart. It bounds the oriented ratio of one parent denominator to the sum of both, then reverses the Euclidean subtraction steps to recover low bits of the index. At the 49/400 floor the ratio belongs to [13971/16384,13973/16384] or [13981/16384,6993/8192]. The total width is 7/16384.

| Scaled displacement floor | Possible ages | Retained case intervals | Independently checked linear contradictions |
|---|---|---:|---:|
| 1/9 | 4, 5, 6 | 18 | 903 |
| 3/25 | 4, 5 | 4 | 416 |
| 49/400 | 4 | 2 | 347 |

A separate theorem checks every split candidate through level 22,865,466. For the five midpoint returns that reach the local window, a signed mesh enclosure of depth at most 18 clears one half of the candidate interval. The enclosure test has an exact description in terms of the second iterate of the question-mark function. [Early hull witnesses](EarlyHullWitnesses.lean) · [Second-iterate characterization](TwoIterateMeshHulls.lean)

Both alternatives in the main disjunction remain open. Run `python3 verify_first_reversal_residues.py` to verify the discarded intervals with exact rational arithmetic and reconstruct the five enclosures. [Kernel audit](FirstReversalResidueAudit.lean) · [Replay](verify_first_reversal_residues.py)
