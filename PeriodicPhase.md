# Recovering the first-reversal angle from an odd denominator

If there are additional fixed points, then either a reduced rational in `(5/12,3/7)` has denominator above `2^11432737` and scaled displacement below `49/400`, or the central Farey denominator at a first reversal has odd part **greater than 100,000**. This excludes every power-of-two multiple of every odd integer through 99,999.

Write `q=2^t r` and the signed mesh residual as `2^t e`. Set `c=(r−e)/2`. The following recurrence determines the backwards Stern–Brocot digits available at that mesh vertex.

```
bit  = c mod 2
next = (c + bit·r)/2
```

For any number of steps within the mesh depth, the proof converts these digits into an interval for the true Farey angle. A zero digit sends an interval endpoint `x` to `1/(2−x)`. A one digit sends it to `x/(1+x)`. The endpoints start at zero and one, and the maps compose with the least significant digit outermost. The phase returns to its initial value after `φ(r)` steps. Thus the digit rule is periodic and depends only on the two small integers, even when the Farey denominator itself is enormous.

The arithmetic sieve left 13 candidate pairs up to 100,000. Forty digits place each candidate’s angle inside a rational interval. For three candidates the inequalities at the first reversal already fail. For the other ten, an earlier Farey vertex or one of its descendants violates a necessary displacement or ordering inequality. The deepest contradiction in the independent replay occurs after 17 ancestor steps. Lean checks every interval, each exclusion, and coverage of the full range.

[Formal alternative](RationalOrPeriodicPhase.lean) · [Digit recovery](PrimitivePhaseLock.lean) · [Periodicity](PeriodicPrimitivePhases.lean) · [Thirteen geometric certificates](PrimitiveCases100000.lean) · [Coverage proof](OddPartHundredThousand.lean) · [Independent replay](verify_periodic_phase.py)
