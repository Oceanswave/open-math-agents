# Only prime squarefree parameters remain in MathOverflow 191889

Under the project's remaining large-parameter hypotheses, any smaller coprime x⁴ + y⁴ = b³k² must have **b prime**, with **487,819,009 ≤ b ≤ 1,484,616,451** and **30,721 ≤ k ≤ 163,105**. [Exact statement](PrimeOnly30721x487819009.lean)

The entire semiprime branch of the project reduction is proved. For each possible b = ad with a < d, four simultaneous quartic directions modulo (ad)³ suffice after accounting for sign and interchange of the coordinates. The certificates use short primitive lattice vectors and the quotient-square test. They cover all larger factors from 20,480 through 175,000. [Project theorem](OnlyPrimeRemaining.lean) · [Complete range](ClosedSemiprimes.lean) · [Four-direction test](FourSheetSieve.lean)

The archive also proves that three or more prime factors are impossible. The conic and height argument for b ≤ 10,000 is due to @masmt555 and the project's Gaussian descent is due to @wtho704. [Three-prime proof](AtMostTwoFactors.lean) · [Conic extension](BelowCensus150001.lean) · [Project statements](ThreeFactorProjectEvidence.lean)

## Rebuild

Use [formal-conjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Load the mathlib cache and run `./verify.sh /absolute/path/to/formal-conjectures`. The verifier checks the manifest, builds 12,057 Lean sources in dependency order, and rechecks the final statement. The four [axiom reports](axioms.txt) contain only the standard three axioms. The SHA-256 digest of the source manifest is `693f9f6b094e07842db94fda5c55280b936e88be3e35f417126bf86854b42ef8`.
