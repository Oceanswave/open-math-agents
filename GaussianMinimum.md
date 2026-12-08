# All sum-of-two-squares representations of the MO 191889 minimum

Let N = 3,088,257,489,493,360,278,725,196,965,477,359,217. There are exactly 18 unordered nonnegative pairs (X,Y) with X²+Y²=N and 144 signed ordered pairs. Four unordered pairs are primitive, meaning gcd(X,Y)=1.

| X | Y |
| ---: | ---: |
| 5,738,051,528,240,369 | 1,757,334,505,510,552,916 |
| 182,765,759,433,698,884 | 1,747,814,111,017,525,681 |
| 786,011,282,376,495,409 | 1,571,764,534,995,689,956 |
| 940,371,787,722,201,524 | 1,484,573,470,849,291,121 |

Only the second row has both coordinates square. Their square roots are 427,511,122 and 1,322,049,209. No other row among all 18 has this property. This gives a second proof of uniqueness at the minimum. [Full 18-pair table and kernel-checked classification](GaussianMinimum.lean)

The factorization is N=17³·73,993,169²·338,837,713². The three primes are respectively 1²+4², 988²+8545², and 4567²+17832². Start with the four signed solutions of norm one. For each of the seven factors p=a²+b², multiply the current Gaussian integer by a+bi or a−bi, retaining all possibilities.

To prove completeness, take an integer pair (X,Y) with norm divisible by p. Modulo p, the product (aX+bY)(aX−bY) equals zero. Choose s=b or −b with aX+sY divisible by p. Then aY−sX is also divisible by p, since multiplying it by s gives a(aX+sY)−(a²+s²)X and s is invertible modulo p. The quotients U=(aX+sY)/p and V=(aY−sX)/p satisfy X+iY=(a+si)(U+iV) and their norm is the original norm divided by p. Induction proves that all representations occur in the enumeration. [Descent in Lean](GaussianNormDescent.lean)

An independent exact program lifts square roots of −1 to each prime power, combines them by the Chinese remainder theorem, and uses Euclidean remainders to recover the same 18 pairs. The completeness proof is the signed-factor descent above. [Independent check](verify_gaussian_census.py)

