# Primitive quartic sums with prescribed square part

Let M = 17³ · 73993169² · 338837713², the least powerful sum of two coprime positive fourth powers. For every B there are coprime positive integers x,y and a squarefree integer t > B, coprime to M, with x⁴ + y⁴ = Mt.

The fraction of such pairs among coprime ordered pairs in [1,H]² tends, as H grows, to

    D · 3209174495840206848 / 171935246120855614605921930848232254851171468510689031,

where D is the product of 1 − 4/[p(p+1)] over primes p ≡ 1 modulo 8. This density lies between 1.8322707 × 10⁻³⁵ and 1.8322784 × 10⁻³⁵.

The proof first allows any congruence condition P of period m > 0. Impose P on primitive pairs and exclude square divisors at primes outside m. The limiting density is the primitive residue fraction for P times D, divided by the local avoidance factors for primes dividing m. Finite sets of outside primes separate by the Chinese remainder theorem. A uniform bound on the fraction of pairs with any large prime-square divisor justifies passing to the limit. Specializing P to exact valuations 3, 2, 2 gives the displayed constant. Its strict positivity forces arbitrarily large represented multipliers.

[Prescribed density theorem](PrescribedQuarticSquarePart.lean) · [Exact local factors and factorization](MinimumQuarticSquarePart.lean) · [Unbounded multipliers](UnboundedMinimumMultiples.lean) · [Independent arithmetic](verify_prescribed_squarepart.py)

