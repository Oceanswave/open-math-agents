# A 24-symbol lower bound for the Landau relation

MathOverflow [question 498138](https://mathoverflow.net/questions/498138) gives a 24-symbol sentence for the assertion that primes of the form $n^2+1$ occur at unbounded $n$. Its atomic equality, before negation, defines the relation

$$R(x,y,u,v) \iff (x+y)^2+1=(u+2)(v+2).$$

**Theorem.** In the term language $0,s,+,\times,x,y,u,v$ over the natural numbers, any equality $A=B$ defining $R$ on every quadruple has $|A|+|B|\ge15$. The same bound holds for an inequality defining the complement. Each occurrence of a variable, constant, successor or binary operation costs one symbol. With the displayed four quantifier/binder pairs and one comparison, the minimum is therefore 24.

The theorem allows both terms to use all four variables. For example, moving terms across the equality or replacing both sides by polynomials with the same equality set is covered. Other relations can give equivalent quantified sentences. Finding the shortest open sentence in the entire language remains a different question.

## Two points suffice

Take $P=(1413,1140,360,18003)$ and $O=(0,0,0,0)$. At $P$, $2553^2+1=362\cdot18005=6517810$. At $O$ the sides are 1 and 4. Any equality defining $R$ must hold at $P$ and fail at $O$.

Associate to each term $t$ the pair $(t(P),t(O))$. The following finite calculation shows that whenever two terms of combined size at most 14 agree at $P$, they also agree at $O$.

1. At size one the pairs are $(0,0)$ and $(p,0)$ for the four coordinates $p$ of $P$.
2. At size $n$, take the coordinatewise successors from size $n-1$. For each $i+j=n-1$ with $1\le i\le j$, add the coordinatewise sums and products of the pairs at sizes $i,j$. Structural induction gives exactly all the reachable pairs. Commutativity allows the restriction $i\le j$.
3. For each smaller term size $i\le7$, index its pairs by their first coordinate. Check that the second coordinate is unique there and agrees with every pair of size $j$ for $i\le j\le14-i$ sharing that first coordinate.

[verify.py](verify.py) runs this calculation with exact integers, without pruning, and checks the witness $P$. Run `python3 verify.py`. At sizes 11, 12 and 13 the sets contain 203402, 672800 and 2344509 pairs. The reference run took about five seconds and used about 0.5 GB. The source formula attains the bound with term sizes 8 and 7.

Reversing the polarity of the comparison cannot give a pointwise representation either. Fix $y,u,v$ at their coordinates in $P$, and vary $x$. The relation holds just at $x=1413$. If two term polynomials were equal everywhere else along this line, their difference would have infinitely many roots, forcing equality at 1413 too.

## Lean result

[LandauSyntax.lean](LandauSyntax.lean) proves the lower bound in the case where the signed polynomial difference is a positive integer multiple of the displayed difference. It uses structural induction on terms and a separate small enumeration of their values on two coordinate planes. Lean checks this theorem in the kernel with the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The full pointwise theorem above uses the larger two-point calculation in Python.
