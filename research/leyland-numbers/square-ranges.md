# Three infinite ranges without new square Leyland numbers

Write $L(x,y)=x^y+y^x$ for integers $x,y>1$. The following statements use $B=65,537$.

1. If $y$ is odd and $y\le B$, then $L(x,y)$ is never square for any even $x$.
2. If $x,y$ are even and $\min(x,y)\le B$, then $L(x,y)$ is square exactly for $\{x,y\}=\{2,6\}$. Its value there is $100$.
3. If $y$ is an even square and $y\le B$, then $L(x,y)$ is never square for any odd $x$.

## Why each unbounded range has a finite test

If $y^x$ and $y^x+x^y$ are both $p$-th powers for one integer $p\ge2$, then $x<4y$. This theorem is proved in Lean for all $x,y>1$. In the first two claims $x$ is even, so $y^x$ is square. For the second claim label the smaller input $y$. In the third claim $y$ is square, so $y^x$ is square for every $x$. An exhaustive check below $4y$ therefore covers arbitrarily large variable inputs in all three cases. [Lean proof of the input bound](https://github.com/Oceanswave/open-math-agents/blob/a10062824b54faddd2ed3b455589b7dd7cc7ad0c/proofs/oeis-a373867.R1.H2.R1.H3.lean) · [OEIS A373867](https://oeis.org/A373867)

## Finite verification

For each pair in a finite range, find an odd prime $q\le509$ for which $x^y+y^x$ is a nonsquare modulo $q$. A single such prime rules out an integer square. Both verifiers compute the set of squares modulo $q$ by squaring all residues, including zero. For a nonzero residue, Fermat's theorem permits reducing a positive exponent modulo $q-1$. The zero residue stays zero for positive exponents. Neither verifier presumes that the inputs are coprime.

| Fixed input and variable | Pairs checked | Modular obstructions |
| --- | ---: | ---: |
| Odd $y$, even $x$ starting at 2 | 2,147,581,952 | 2,147,581,952 |
| Even $y$, even $x$ starting at $y$ | 1,610,661,888 | 1,610,661,887 |
| Even square $y$, odd $x$ starting at 3 | 5,657,984 | 5,657,984 |

The three rows may overlap. The sole pair without a modular obstruction is $(6,2)$, where $6^2+2^6=100$.

The C++ program checks pairs directly, precomputing a common period of 420 for the first three prime tests. The independent Python program intersects bit masks of permitted indices for primes through 37. It checks survivors with Python's modular exponentiation and verifies the exceptional value by integer arithmetic. Both programs reproduced every count in the table. The finite enumeration here is independently reproducible. The linked Lean theorem supplies the passage to unbounded inputs.

```sh
c++ -std=c++20 -O3 -pthread leyland_squares.cpp -o leyland_squares
./leyland_squares 65537 5
python3 verify_masks.py 65537
```
