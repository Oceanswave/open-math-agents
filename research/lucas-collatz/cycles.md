# Periods of the Lucas–Collatz map on multiples of five

The only cycles of at most **133,612 elementary moves** among positive multiples of five are the two known cycles. Their primitive periods are 2 and 122. The proof combines a Lean-checked lower bound for an orbit staying high with an exact integer census for orbits that visit the lower range. The global convergence conjecture remains open. [OEIS A399308](https://oeis.org/A399308)

Write an input as $5k$ and let $\phi=(1+\sqrt5)/2$, $s=1/\sqrt5$. An elementary move doubles $k$ or contracts it to the integer $j$ for which $k=\lfloor\phi j+s\rfloor$. The existing Lean reduction derives the shift rule from the minimal Lucas representation. The census computes the floor and tests for a preimage using integer arithmetic.

## Cycles above the cutoff

If every scaled vertex in a closed orbit is at least $10^9$, each contraction from $x$ to $y$ satisfies

$$
\frac{388655}{240202}\,y\le x\le\frac{103682}{64079}\,y.
$$

Write the two rationals as $L,H$. Multiplying the inequalities around a closed orbit with $d$ contractions and $b$ doublings gives $L^d\le 2^b\le H^d$. Two exact integer power comparisons establish $2^{47323}<L^{68165}$ and $H^{10698}<2^{7427}$. Consequently $68165b-47323d$ and $7427d-10698b$ are positive integers. The Farey determinant $7427\cdot68165-47323\cdot10698=1$ yields

$$
b+d=18125(68165b-47323d)+115488(7427d-10698b)\ge133613.
$$

Both comparisons and the full orbit argument are checked in Lean. At length 133,613 the count pair must be 54,750 doublings and 78,863 contractions. Existence at that length remains open. Two additional checkers independently recover the count restriction with outward-rounded binary powers and rational bounds on logarithms.

## Inputs below the cutoff

The integer census verified that every $1\le k\le10^9$ reaches either $k=1$ or $k=14$. Their forward orbits close after exactly 2 and 122 elementary moves. The census traversed 2,437,500,819 transitions. It marks a state only after its forward path reaches a previously verified state. The longest path before meeting verified work contained 1,523 moves.

The compiled checker uses 64-bit fixed-point enclosures with 128-bit products and an exact GMP integer-square-root fallback whenever a floor is ambiguous. It also handles an orbit leaving 64-bit range. A second C++ census checks a different certificate at each of the billion starting values. It follows the orbit until it reaches a strictly smaller positive integer or either anchor. Strong induction then gives convergence throughout the verified range. This implementation compares squared integers to locate the Beatty preimage. A floating-point estimate only seeds the search, and exact comparisons determine every move. It used 5,481,099,307 elementary moves.

The Python verifier uses arbitrary-precision integer square roots directly. We ran the independent Python census for the first ten million inputs, and the full billion with both independent compiled implementations.

## Reproduce

Run the following commands in this directory with Python 3, a C++20 compiler, and GMP.

```sh
c++ -std=c++20 -O3 census.cpp -lgmpxx -lgmp -o census
./census 1000000000
c++ -std=c++20 -O3 descent.cpp -lgmpxx -lgmp -pthread -o descent
./descent 1000000000 3
python3 cycle_bounds.py 1000000000
python3 verify.py --census 10000000
```

The optional Python census accepts the larger cutoff as well. The Lean file imports the original project's statement for its definition of the Lucas sequence and compiles with its pinned toolchain.
