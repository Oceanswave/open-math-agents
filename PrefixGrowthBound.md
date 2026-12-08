# Diameter of the lower fixed set and the earliest possible reversed edge

Any two fixed points of Minkowski’s question-mark function in \((0,1/2)\) differ by at most \(2^{-2,611,642,638}\). No adjacent Farey edge in the lower seed can have displacement positive at its left endpoint and negative at its right endpoint through depth **2,611,642,638**. These are finite computer-assisted conclusions. Lean proves the implications from the digit prefix and the integer block scores. The two-billion-level GMP replay and a further integer scan supply the numerical inputs. [Diameter and reversal theorems](CommonPrefixDiameter.lean) · [Digit-prefix replay](TwoBillionFarey.md)

Every lower fixed point shares 2,286,455,625 binary digits. Split the first 2,286,454,784 of them into 2,232,866 consecutive blocks of 1,024. For a block with determinant-one digit matrix \(\bigl(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\bigr)\), set \(g=1+4bc\). Applying the block multiplies the product of the two Farey denominators by at least \(g\), for any starting positive denominators. The sum of \(\lfloor\log_2 g\rfloor\) over the complete blocks is exactly 2,611,642,638. Their final Farey interval therefore has width at most the reciprocal of two to that power and contains every lower fixed point. [Block inequality](BlockGain.lean) · [Integer scan](prefix_gain_scan.cpp) · [Scan output](prefix-gain-1024.txt)

A reversed edge at any depth has a descendant of the same orientation at every subsequent depth. The nested descendants determine a fixed point. On its binary prefix at every depth starting with that edge, the product of the denominators is strictly smaller than two to the depth. The product is nondecreasing along prefixes. A reversal at or before the displayed cutoff would therefore contradict the common-prefix lower bound at the cutoff itself. [Descent and prefix monotonicity](ReversalPrefixGrowth.lean)

## A necessary digit-frequency condition for any two lower fixed points

Between any two distinct lower fixed points there is a fixed \(x\) and a base-32 digit \(i\) whose limiting lower frequency in the base-32 expansion of \(x\) is at most \(5/161\), strictly less than the uniform frequency \(1/32\). Explicitly, for some constant \(C\), arbitrarily long prefixes of \(m\) digits satisfy \(161\,\operatorname{count}_i(m)<5m+C\). Thus proving simple normality in base 32 for every fixed point of the lower seed would settle the original five-point question. Simple normality and an unbounded exclusion of reversals remain open. [Lower-frequency theorem](AbnormalLowerFixedPoint.lean) · [Implication for the original statement](Base32FiveCriterion.lean)

For the five-bit blocks the product of all 32 integer gains is at least \(2^{161}\). If all digit counts exceed the bound, the area grows faster than the bound for a fixed point with an inward-facing displacement. The witness between two fixed points satisfies that area bound at every depth. In the shared prefix, each of the 32 digits occurs at least 14,280,269 times in 457,291,125 groups. The last prefix with \(161\min_i\operatorname{count}_i(m)<5m\) has 4,298,391 groups. [Five-bit arithmetic](FiveDigitGrowth.lean) · [All digit counts](base32-prefix-metrics.txt)

To regenerate and scan the full shared prefix, run the following commands from the proof archive.

```sh
python3 verify_two_billion_farey.py --replay --save-prefix shared.bits
python3 verify_prefix_growth.py --prefix shared.bits
```

The prefix verifier checks the SHA-256 digest before running the two scanners. Its default short test compares both C++ programs against a separate direct digit-by-digit calculation. [Verifier](verify_prefix_growth.py) · [Lean axiom audit](PrefixGrowthAudit.lean)

