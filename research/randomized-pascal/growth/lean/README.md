# Lean proofs of growth in the randomized Pascal triangle

`RandomizedPascal.expected_row_mass` bounds the expected sum in row $n$ below by $(2000010/3004850)(10001/10000)^n$. The theorem covers every $1/5\le p\le1$ on an arbitrary probability space with independent Bernoulli coins of bias $p$. `RandomizedPascal.expected_mean_diverges` proves that the expected average entry in the first $N$ rows tends to infinity. [Theorem statements](PascalAtOneFifth.lean) · [Mathematical argument](../README.md)

The second certificate covers every $199/1000\le p\le1$. Its Lean theorems give the expected-row lower bound $(1999998/3144394)(10001/10000)^n$, divergence of the expected prefix mean, and a zero first-parent mean when a finite-mean law has the same frequencies for every exact left, right, and updated triple. [Theorem statements](PascalAt199.lean) · [Exact certificate and proof](../lower-bias/README.md)

## Build

The package pins Lean 4.33.1 and its Mathlib revision. Run these commands from this directory in a shell with Elan installed.

```sh
lake exe cache get
for file in cases/PascalWiring_*.lean; do
  target=$(basename "$file" .lean)
  lake build "+$target" || exit 1
done
lake build +PascalAtOneFifth
```

The loop checks one ordering and control at a time and retains Lake's build cache between runs. The final build prints the axioms for both theorems. Each uses `propext`, `Classical.choice` and `Quot.sound`.

For the extended range, use the same checkout and cache. The 96 local checks and their identifications with the parent and child observables use the shared cone checker. Building them in succession bounds memory use.

```sh
for file in cases/Pascal199Wiring_*.lean; do
  target=$(basename "$file" .lean)
  lake build "+$target" || exit 1
done
lake build +PascalAt199
```

The extended local lower bound is $P(x,y,z)\ge30000(x+y+z)$ for nonnegative arguments. Combined with the transition inequality, it shows that any distribution of four parents with finite coordinate means, equal expected potential and flux on the two neighboring triples, and the same expected potential after updating must have zero first-parent mean. [Lower bound](Pascal199Coercive.lean) · [Stationary-law proof](Pascal199Stationarity.lean)

## How to read the proof

1. The original row recursion fixes the two endpoints at 1. Padded rows and finite Bernoulli sums express the conditional expectation of any triple of neighboring children. [Row definitions and finite laws](PascalFifthBase.lean)
2. Fix the ordering of the four parents and write each value as a sum of nonnegative increments. The potential and the flux then reduce to a linear form plus a signed sum of absolute linear forms. The coefficient-collection checker proves that each reduced expression equals the corresponding Pascal update for every choice of increments. [Observables and weights](PascalOneFifth.lean) · [Coefficient checker](PascalForms.lean)
3. The cone checker splits a cone along a pair of rays and proves its two children cover the parent. On each leaf, a negative multiple of an absolute value is bounded below by interpolation from the four generators. For a positive multiple, an integer slope between $-65536$ and $65536$ provides a linear lower bound after scaling. All four generator inequalities are checked by kernel reduction. The 96 cases use 5,466 splits and 5,562 leaves altogether. [Cone checker](PascalCone.lean) · [Case certificates](cases)
4. Four finite distributions interpolate the Bernoulli bias over the whole interval. Summing consecutive triples cancels the flux. The potential starts at 2,000,010 and is at most 3,004,850 times the row sum. The resulting exponential lower bound implies divergence of the expected mean. [Bias interpolation](PascalFifthBias.lean) · [Row summation](PascalFifthRows.lean) · [Growth and limit](PascalFifthGrowth.lean)

Each `PascalFifth_i_k` module proves its reduced expression nonnegative. Its `PascalWiring_i_k` partner verifies that expression against the original potential on the Pascal children. Here $i$ selects one of the 24 parent orderings, and $k$ counts the positions forced to use a sum. Both checks use exact integers. The separate Python ray enumeration gives a second way to reproduce the local inequalities. [Ray verifier](../verify.py)

The row definitions follow the Open Math Agents translation credited to @tox5tox5. [Original problem](https://mathoverflow.net/questions/479618/randomized-pascals-triangle-what-is-the-average-of-all-the-numbers) · [Project statement](https://github.com/lefttosolve2/open-math-agents/blob/43e7c5da8051d9995ee1a40517e5cb3f061b3259/statements/mo-479618.lean)
