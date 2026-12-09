# Ordinary limits of central twist sums

Suppose the ordinary partial sums of a complex sequence converge to `L`, allowing conditional convergence. At radius `r=m/(m+1)`, sum the first `(m+1)²` damped terms. These finite sums converge to the same `L`. The proof obtains a uniform coefficient bound from the bounded partial sums, applies Abel’s limit theorem on the real radius, and removes the tail. [Lean proof](ConditionalTwistAbel.lean).

For real `0≤r≤1`, the damped sum through index `N` is also a convex combination of the first `N+1` ordinary partial sums. The last partial sum has weight `rᴺ`. The earlier weights are `(1−r)rᵏ` for `0≤k<N`. Lean proves the exact complex identity and its norm error bound. [Finite weight formula](ConvexAbelWeights.lean).

For the central series of the curve `y²=x³−4x` twisted by the Jacobi character, the open obligations are ordinary convergence and the implication from a nonzero ordinary limit to rank zero of the quadratic twist. The project checker accepted the reduction and the Abel step. [Project proofs and verdicts](project-even-tunnell).

Over a discrete valuation ring, a model with unit discriminant and the minimal model chosen by the library both have good reduction. The displayed curve has discriminant `2¹²`. Its explicit reductions have four rational points each over the fields of three and five elements, giving traces zero and two. The identification of those two explicit reductions with the library’s chosen reduced models requires a change of variables over the valuation ring. [Good reduction](OddGoodCurveModels.lean), [finite-field point counts](OddAffineTraces.lean), and [independent replay](verify_ordinary_twist.py).

