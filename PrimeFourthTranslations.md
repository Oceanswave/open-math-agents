# Two translations of the exceptional sets

Write R(n) when n is a sum of distinct prime fourth powers. Two families of identities hold for **all** nonnegative n.

| Residue of n modulo 240 | Equivalent statements | Finite-range operation on a representation |
| --- | --- | --- |
| 109 through 144 | R(n) ⇔ R(n+544) | Replace 3 by 5, adding 5⁴−3⁴ |
| 78 through 94 | R(n) ⇔ R(n+625) | Insert 5, adding 5⁴ |

Consequently 53 pairs of columns in the [residue census](fourth-power-residue-counts.tsv) are related term by term. For a source residue r in the first family set t=r+64, and in the second set t=r+145. Its paired column t has exactly two extra exceptions, t and t+240. All remaining exceptions in column t are the exceptions in column r shifted by the indicated amount. This explains the difference of two in each of the 53 pairs of counts without recomputing the counts. [Membership theorems](SmallPrimeTranslations.lean) · [Set bijections and cardinalities](TranslatedExceptionClasses.lean)

Up to the last exception, 340,250,525,752, a representation uses at most 75 primes above 5. Their fourth powers are all 1 modulo 240. On residues 109 through 144 the set must therefore contain 3 and omit 5. On the paired residues 173 through 208 it must contain 5 and omit 3. Exchanging these two primes preserves all other summands. The 625 translation uses the previously proved insertion rule. Once a translation crosses the last exception, the [two-largest-exceptions theorem](LargestTwoExceptions.lean) settles the short boundary interval and the global upper bound settles the rest.

For each target residue t, its first two entries t and t+240 are exceptions. In these ranges the entries exceed 97=2⁴+3⁴ and are smaller than 5⁴. The exact decomposition follows by reversing the translation at each later entry.

An independent enumeration of the eight small-prime subset sums and the 76 possible large-prime counts finds 187 distinct templates among the 240 residues, up to a common translation of the small-prime sums with the large-prime counts fixed. Exactly 53 residue pairs have matching templates. The program also compares all 53 resulting identities with the archived census. [Independent check](verify_small_prime_translations.py)

