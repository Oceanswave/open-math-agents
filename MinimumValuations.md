# Counting the exact valuations at the powerful minimum

The minimum in MO 191889 is \(N=17^3\,73993169^2\,338837713^2\). Among ordered residue pairs modulo \(N\operatorname{rad}(N)\), exactly **31,805,349,150,429,329,388,437,364,140,077,993,771,780,340,053,886,402,314,586,954,324,212,973,568** have a fourth-power sum divisible by precisely the indicated powers of these three primes. Other prime factors of the sum are unrestricted. The unique minimum representation has this valuation pattern. [Exact Lean count](MinimumValuationProfile.lean) · [Minimum representation](MinimumRepresentation.lean)

For a prime \(p\), let \(A_e\) count ordered solutions of \(x^4+y^4=0\pmod{p^e}\), including the singular ones. Each solution has \(p^2\) lifts when the modulus is multiplied by \(p\). Of these lifted pairs, exactly \(A_{e+1}\) have quartic sum still divisible by the larger power. Thus the number with valuation exactly \(e\), measured modulo \(p^{e+1}\), is \(p^2A_e-A_{e+1}\). This applies also at \(e=0\). [Partition proof](ExactQuarticValuations.lean) · [Recurrence for every prime](AllQuarticCounts.lean)

For all three factors of the minimum, the local answer simplifies to \(4p^e(p-1)^2\). The Chinese remainder equivalence applies separately to both coordinates and preserves each local predicate. Multiplying the local counts gives the displayed integer. [CRT proof](QuarticValuationCRT.lean)

A separate verifier uses histograms of fourth-power residues for eight primes and their powers through modulus 100,000. It also checks composite moduli directly and evaluates the closed forms for the three primes. [Verification](verify_exact_quartic_valuations.py)

