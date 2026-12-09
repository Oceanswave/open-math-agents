# Two secant tests for the five fixed points

The canonical lower fixed point has a rational secant of slope greater than (37/10) in every neighborhood. This holds without assuming uniqueness. A point witnessing an extra downward crossing, if one exists, has arbitrarily close secants of slope at most (27/100) and upper limiting secant slope at most (199/100). [Canonical rational probes](SecantBandOscillation.lean) · [Joint obstruction](FixedChordOscillation.lean)

As a result the five-point conjecture is equivalent to the following assertion about the lower fixed points in ((5/12,3/7)). At each such point (x), one of the following must hold.

1. Every neighborhood contains a rational (t) with (|F(t)-x|>(37/10)|t-x|).
2. In some neighborhood, every (t
e x) satisfies (100|F(t)-x|>27|t-x|).

The canonical point satisfies the first test. A downward crossing supplies a single fixed point at which both tests fail. Establishing the assertion for every fixed point remains open. The project checker accepted the reduction and its obstruction theorem. [Equivalence](TwoThresholdSecants.lean) · [Project sources and verdicts](project-oscillatory-secants)

There is also a statement at **every** (xin[0,1]), including the endpoints. If every sufficiently close rational Farey probe has secant slope between (l) and (u), then (100lle27u). Indeed, a sufficiently small Farey cell containing (x) has its chord slope in the same interval. The two endpoint inequalities add, and all descendants containing (x) inherit the same bounds. A 35-level arithmetic certificate precludes confinement in this band when (100l>27u). The argument permits (x) itself to be a Farey vertex. [Secant inequalities](SecantBandOscillation.lean) · [Arithmetic certificate](FareyChordBudget.lean)

An independent exact-integer check used the terminal dyadic bracket to select specific rational endpoints through 4,096 levels. Every 35-level window contained a certified endpoint of slope greater than (37/10) for the canonical fixed point. [Replay](verify_steep_farey_endpoints.py) · [Finite counts and digest](steep-farey-endpoints.txt) · [Lean axiom audit](TwoThresholdAudit.lean)
