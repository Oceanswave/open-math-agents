# A generating function for exact fourth-power valuations

For a prime $p$, let $E_e$ count the ordered pairs modulo $p^{e+1}$ for which $p^e$ divides $x^4+y^4$ and $p^{e+1}$ does not. Write $F_p(T)=\sum_{e\ge0}E_eT^e$.

For odd $p$, put $c=4$ if $p\equiv1\pmod 8$ and $c=0$ otherwise. Write $a=p^2-1-c(p-1)$. Then

$$
F_p(T)=\frac{a+\bigl(cp(p-1)^2-pa\bigr)T}{(1-pT)(1-p^6T^4)}.
$$

For $p=2$ the answer is $(2+4T)/(1-64T^4)$. An odd prime outside the class $1\bmod 8$ can occur only to an exponent divisible by four. At 2, only exponents congruent to 0 or 1 modulo four occur. All three primes dividing the powerful minimum are $1\bmod 8$. [Lean proof of both identities](QuarticShellSeries.lean)

The proof partitions pairs by divisibility of both coordinates by $p$. Removing a common factor shifts the valuation by four. For every $e\ge0$ this yields $E_{e+4}=p^6E_e+cp^{e+4}(p-1)^2$, with $c=0$ at 2. The first four counts complete the coefficient proof in the ring of formal power series over the integers. [Recurrence and initial values](QuarticShellRecurrence.lean)

The probability of valuation $e$ for two uniform residue classes at precision $p^{e+1}$ is $E_e/p^{2(e+1)}$. Thus the probability generating function is $F_p(z/p^2)/p^2$. An independent checker compares 81 coefficients per prime with the finite lift counts for every prime below 200 and the two large prime divisors of the minimum. It tests small moduli by enumerating fourth-power residues. [Reproduction](verify_quartic_shell_series.py)

