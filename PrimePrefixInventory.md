# Project certificates for 219 of the 251 twist sums

The project checker accepted the 120 prime inputs from 41 through 4,969, and the 49 from 5,009 through 7,121. Together with the previously accepted 37 primes through 8,521, these certificates establish the exact values for 206 primes. The three proofs use 439,100 half-sum terms in 3,533 blocks. [First group verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1-verdict.json) · [Second group verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2-verdict.json) · [Independent replay](verify_prime_prefix.py)

All thirteen composite inputs have already passed the checker. This gives 219 individual certificates. The remaining project group consists of 32 primes from 8,537 through 9,929. Lean checks the count and the exact list difference. The complete written proof already evaluates the sums on all 251 inputs. [Inventory proof](PrimePrefixInventory.lean) · [Full arithmetic table](EvenTwistSymbols.md)

