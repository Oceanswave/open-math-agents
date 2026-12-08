# Prime-sized searches on three quartic covers

For each prime $p$ among the 23 remaining after the class-number comparison, the three equations

$$r^4+s^4=pz^2,\qquad r^4+4s^4+12r^2s^2=pz^2,\qquad r^4+4s^4-12r^2s^2=pz^2$$

have no positive-integer solution with $r<p$ and $s<p$. This finite exclusion even allows noncoprime parameters and either parity. The equivalence with the original prime-area condition uses the additional primitivity and parity hypotheses specified in the project reduction. Thus any witness for one of these 23 primes must have $\max(r,s)\ge p$. The all-height exclusion is open. [Formal box theorem](PrimeSizedQuarticBoxes.lean) · [All-height characterization](RecoverQuarticCovers.lean) · [Class-number comparison](QinClassPairs.md)

For $0<s<p$, the modular slope $r/s$ is defined in $\mathbf{F}_p$. Each of the three quartics has just four possible slopes for each of the 23 primes. For each possible slope and each $1\le s<p$, there is one possible $r$ in the box. The certificate checks the normalized quartic value for a positive square using integer arithmetic. [Slope argument](QuarticCoverSieve.lean) · [Certificate for $p=9521$](CoverBox9521.lean)

The independent replay finds the roots by solving quadratic equations, reconstructs $s$ from $r$ using the inverse slope, and checks all 1,539,748 positive normalized values. There are 276 roots across the 69 prime-and-equation pairs. [Search data](prime-sized-boxes.json) · [Replay](verify_prime_sized_boxes.py)

The project checker accepted the reduction, its all-height equivalence step, and its finite exclusion step. [Reduction verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1-verdict.json) · [Equivalence verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2-verdict.json) · [Finite proof verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3-verdict.json)

The 23 primes are 1,601, 3,889, 4,049, 4,801, 5,153, 5,233, 5,441, 5,569, 5,857, 6,337, 6,529, 7,121, 7,841, 8,209, 8,353, 8,369, 8,513, 8,609, 8,641, 9,137, 9,473, 9,521, 9,601.

