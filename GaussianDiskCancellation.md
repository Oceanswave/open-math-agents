# Ordinary convergence of the central Jacobi twists

Write `a_n` for the coefficients of the rational elliptic curve `y² = x³ − 4x`. For each fixed positive odd integer `b`, the ordinary series `Σ (n/b) a_n/n` converges. The tail after index `N` is `O_b(N^(−1/6))`. The coefficient formula below is kernel-checked. The convergence proof also uses Theorem 1.9 of Iosevich and Wyman, a published analytic result.

## The exact lattice identity

For every nonnegative integer `n`, the actual coefficient `a_n` is the sum of `x` over all integer pairs satisfying

```
x² + y² = n,    x ≡ 1 (mod 4),    y ≡ 0 (mod 2).
```

For example, at `n=25` the normalized points are `(5,0), (−3,4), (−3,−4)`, with total `−1`. At `n=65` they are `(1,±8), (−7,±4)`, with total `−12`. Lean proves the stronger identity in the Gaussian integers. Multiplication preserves normalization, and division by a normalized Gaussian factor recovers the normalization of the quotient. At split primes the two prime factors cover the next norm shell. Their intersection supplies the subtraction in the Hecke recurrence. At inert primes a second copy of the rational prime is forced in the norm, and the normalized factor is `−p`. Even shells are empty. Induction on the prime powers of `n` identifies the resulting coefficients with the curve’s L-function. [All-index identity](GaussianHeckeIdentity.lean) · [Prime-factor recurrence](GaussianShellRecurrences.lean) · [Weighted disks](WeightedGaussianDisks.lean)

## Cancellation in disks

Set `R = √N` and `L = 4b`. Apply the lattice identity with weight `(n/b)`. Each allowed pair of residue classes `(a,c) mod L` has constant weight `((a²+c²)/b)`. The condition on the two coordinates is also constant within each class. For such a class let `P(a,c;R)` be the sum of the nonnegative first coordinates in the disk of radius `R`. Reflection in the vertical axis changes the signed first-coordinate sum for that class into

```
P(a,c;R) − P(−a,c;R).
```

Iosevich and Wyman’s Theorem 1.9 applies to a translated planar lattice, with one nonnegative coordinate and dimension parameters `(2,1)`. Divide the coordinates by `L`, use the shift `(a/L,c/L)` and radius `R/L`, then multiply by `L` to recover the original first-coordinate weight. Their estimate gives

```
P(a,c;R) = (2/3) R³/L² + O(L (R/L)^(5/3)).
```

Here `2/3` is the integral of the first coordinate over the right half of the unit disk. The identical main term cancels for the reflected class. Summing the finitely many weighted class differences therefore gives `S_b(N) = Σ_{n≤N}(n/b)a_n = O_b(N^(5/6))`. This argument includes `b=1` and permits Jacobi symbols equal to zero. [Iosevich and Wyman, Theorem 1.9](https://arxiv.org/html/1909.11844#S1.Thmtheorem9)

Partial summation bounds the tail by a constant times `|S_b(N)|/N + ∫_N^∞ |S_b(t)|/t² dt`, which is `O_b(N^(−1/6))`. The same argument gives an ordinary Dirichlet-series limit for real part greater than `5/6`. This establishes the convergence input to the proposed rank argument. Identifying a central value as nonzero and deducing rank zero are separate arithmetic steps. [Lean partial-summation implication](OrdinaryDirichletLimit.lean)

The project checker accepted the exact finite weighted-disk identity and the reduction to its disk estimate. The cited weighted lattice point theorem has not yet been replayed in Lean in this archive. Independent arithmetic checks compare every shell through index 8,192 and 72 signed residue-class decompositions. [Exact proof and checker verdict](project-even-tunnell/mo-191889.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2-verdict.json) · [Replay](verify_gaussian_disks.py)
