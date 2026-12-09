# Two direct proofs for the original count reduction

The project checker accepted one standalone Lean file for each of the first two sums in the reduction modulo 240. Their only project dependency is the original four-part count reduction.

| Residues modulo 240 | Classes | Missing positive integers |
|---|---:|---:|
| 0–67, 90–144, 154–212 and 235–239 | 187 | 5,484,474,704 |
| 68–80 and 213–225 | 26 | 12,160,353,750 |

Both proofs check with the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The independent chunk totals give 17,644,828,454 across these disjoint classes. The complete proof for the original conjecture combines all 240 classes and yields 31,332,338,304 missing integers. [First proof](direct-subtotals/oeis-a121571.R1.H3.R1.H1.lean) · [First checker verdict](direct-subtotals/oeis-a121571.R1.H3.R1.H1-verdict.json) · [Second proof](direct-subtotals/oeis-a121571.R1.H3.R1.H2.lean) · [Second checker verdict](direct-subtotals/oeis-a121571.R1.H3.R1.H2-verdict.json) · [Independent subtotal replay](verify_direct_count_subtotals.py) · [Complete theorem](NoeVerified.lean)
