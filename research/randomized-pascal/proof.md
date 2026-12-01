# The second binary digit of the randomized Pascal triangle

Let row 0 be the singleton 1. Each subsequent row has endpoints 1. Independently at each interior site, take the sum of the two parents with probability p and their absolute difference otherwise. Write V(n,j) for the entry in row n, column j, and T_N for the first N rows. Put D_N=N(N+1)/2 and M_N=D_N⁻¹ Σ_{T_N} E[V(n,j)].

**Theorem.** For each fixed 0<p<1, if a site is sampled uniformly from T_N independently of the coins, the probabilities of residues 0 and 2 modulo 4 each tend to 1/2 as N tends to infinity. The combined probability of the odd residues tends to zero. For 0<p<1/2,
    
    liminf M_N ≥ (1−p)/(1−2p).

For p=0, M_N tends to zero. The lower bound for positive p leaves open whether M_N diverges for all positive p, as asked in [MathOverflow 479618](https://mathoverflow.net/questions/479618/randomized-pascals-triangle-what-is-the-average-of-all-the-numbers). A different argument gives divergence for a range of biases above a positive threshold. [Threshold argument](https://vamshij.com/research/randomized-pascal-triangle/)

## The sign in an inverted triangle

Put χ(a)=1 for a congruent to 0 or 1 modulo 4 and χ(a)=−1 otherwise. Both operations agree with addition modulo 2, so V(n,j) has the parity of the binomial coefficient C(n,j), independently of the coins. If both parents are even, both operations give an even child whose sign is the product of its parents' signs. If both parents are odd, their sum and their absolute difference differ by twice their minimum, which is 2 modulo 4. The sign of the child therefore equals χ(|a−b|) times a fresh random sign, equal to −1 with probability p.

Suppose that row m has r+2 consecutive odd sites at columns b through b+r+1. In row m+1 the r+1 children between those sites are even. Conditional on everything up through row m, their signs are deterministic factors times independent random signs of mean 1−2p. As we descend r further rows within this inverted triangle, the even-parent product rule applies at every site. The resulting sign at (m+1+r,b+1+r) is the product of the initial signs with exponents C(r,i), for 0≤i≤r. This follows by induction from Pascal's identity. Put w(r)=#{i : C(r,i) is odd} and q=|1−2p|. Even multiplicities cancel and odd multiplicities leave one copy of the corresponding sign. Consequently

    |E χ(V(m+1+r,b+1+r))| ≤ q^w(r).

This calculation conditions only on the rows preceding the seed row. Neighboring inverted triangles may share randomness.

## Counting the sites

In the polynomial ring over the field of two elements, (1+x)^(2^k)=1+x^(2^k). If d=2^k and 0≤t<d, the odd positions in row d+t thus consist of the odd positions in row t and their translates by d. Also all coefficients in row d−1 are odd, since multiplying 1+x+⋯+x^(d−1) by 1+x gives 1+x^d. These facts give an exact recursive partition of T_(2d) into three copies of the parity pattern of T_d and the central inverted triangle. In row d+t the central sites run from column t+1 through d−1. For such a site j, the r+2 odd parents in the preceding argument lie in row d−1, columns j−t−1 through j, with r=t. The same description holds after translating any of the three copies, because the binomial parity pattern on that copy agrees with the original one. The sign bound is uniform over the past, so the copies need only have the same parity pattern.

The number of odd sites in T_(2^m) is exactly 3^m, by induction. Moreover w(2r)=w(r) and w(2r+1)=2w(r), by squaring the row polynomial and, for odd indices, multiplying by 1+x. Since w(r)≥1,

    Σ_{r<2^k} q^w(r) ≤ (1+q)^k.

Indeed, each pair 2r,2r+1 contributes at most (1+q)q^w(r), and the sum for k=0 is q≤1. The central inverted triangle of side d contributes at most Σ_{t<d}(d−1−t)q^w(t) ≤ [2(1+q)]^k to the sum of absolute expected signs.

Let B₀=1 and B_(m+1)=3B_m+[2(1+q)]^m. Applying the partition recursively bounds the sum of |Eχ| in T_(2^m) by B_m. For z=max(3,2(1+q))<4, induction gives B_m≤(m+1)z^m. Dividing by 4^m shows that the sum is o(4^m). For general N choose the least 2^m≥N, so 2^m<2N. Nonnegativity bounds the sum by that on the enclosing triangle, and division by D_N gives convergence to zero. The same comparison gives odd density tending to zero from 3^m. Thus the average signed expectation tends to zero and the average probability of odd residues tends to zero. Since χ is +1 on residue 0 and −1 on residue 2, the two even residue probabilities tend to 1/2 each.

## The mean

Let S_n be the expected sum of row n, and let e_(n+1) be the sum of |Eχ(V)| over interior sites in that row plus twice the number of those sites with at least one odd parent. For an interior site with parents a,b and tail value Y=|a−b|, the inequality Y≥1−χ(Y) holds for every outcome. If both parents are even then χ(Y)=χ(V) regardless of the current coin. At any remaining site the two signs differ by at most 2. Hence

    E Y ≥ 1 − |Eχ(V)| − 2·1{at least one odd parent}.

The parent parity indicator is deterministic. The coin at the child is independent of its parents. Summing the expectation of its head and tail contributions gives, exactly including the two endpoint ones,

    S_(n+1) ≥ 2p S_n + (1−p)(n+2−e_(n+1)).

Indeed the head parent sums over all interior sites total 2S_n−2, including when n=0. The accumulated errors through the first N rows are o(N²). The sign contribution has the preceding bound, and each odd parent has at most two interior children.

Set A_N=Σ_{n<N} S_n. Summing the row inequality for n=0,…,N−1 gives

    A_(N+1) ≥ 2p A_N + (1−p)D_(N+1) + p − o(N²).

Divide by D_(N+1) and use D_N/D_(N+1)→1. If L=liminf M_N is finite, nonnegativity gives L≥2pL+1−p. If L is infinite the desired bound is immediate. For p=0 all entries are 0 or 1 by induction, so their sum equals the number of odd entries, of density zero. For 1/2≤p<1 the same prefix inequality also rules out a finite L.

## Large entries and higher moments

There is a direct two-step amplification bound that uses only the three coins below an interior site. Write a,b,c for consecutive parents and suppose b≥t. If a≥c, require the head on the left pair (a,b). Regardless of the outcome on (b,c), the two children then sum to at least a+b+|b−c|≥2b. If a<c, require the other head, which gives the same lower bound. A head at the site below these two children now gives a value at least 2t. The first required position is a function of the past. Conditional on that past the required upper head and bottom head have probability p². Thus the probability of an entry at least 2t in row n+2, column j+1 is at least p² times the probability that row n, column j has value at least t, for every interior j.

Let X_N be the value at an independently and uniformly sampled site of T_N. Iterating along those diagonals and summing over the sites of T_(N−2k) gives, for each fixed k≥0,

    liminf Pr[X_N ≥ 2^(k+1)] ≥ (p²)^k/2.

Indeed all sites of residue 2 are interior, the translation (n,j)↦(n+2k,j+k) is injective, and D_(N−2k)/D_N tends to 1. The residue-frequency theorem supplies the factor 1/2. The estimate holds simultaneously as a statement for every fixed k. No limit uniform in k is needed.

In particular for every fixed 0<p<1 and every positive integer s satisfying 2^s p²≥1, the expected s-th power of a uniformly sampled entry tends to infinity. For each K and each nonnegative integer a,

    a^s ≥ Σ_{k<K} 2^(ks) · 1{a ≥ 2^(k+1)}.

If there are m nonzero terms, their sum is at most 2^(ms)≤a^s, by the geometric series and s≥1. Taking expectations and the lower limit termwise in this finite sum gives at least (1/2)Σ_{k<K}(2^s p²)^k. Now let K tend to infinity. For example every p≥1/8 has divergent sixth moment, including the equality case p=1/8. The theorem for high moments alone leaves the first moment undecided at low biases.

## Partial construction for the remaining row-potential problem

Write P for expectation over the next row using independent coins. For a row l let H(l) count entries of residue 2 modulo 4 and let T_j(l) count entries ≥2^(j+1), for j≥1. For any row of width n+1 with endpoints 1, the same diagonal argument yields P^(2j) T_j(l) ≥ p^(2j) H(l), independently of the starting parity pattern.

For a fixed k set d₁=4 and d_j=2^j for j≥2. Pointwise in l,

    sum(l) ≥ 2H(l) + Σ_{j=1}^k d_j T_j(l).

This is the binary magnitude bound a≥2·1{a≡2 mod 4}+Σ d_j·1{a≥2^(j+1)} for each integer a. Take the potential

    V_k(l)= Σ_{j=1}^k d_j Σ_{i=0}^{2j−1} P^i T_j(l).

The inner sum telescopes under P−I. It follows that sum(l)+P V_k(l)−V_k(l) ≥ L_k H(l), where

    L_k = 2 + 4p² + Σ_{j=2}^k (2p²)^j       (k≥1).

For nonempty rows the potential is bounded by a constant depending on k times width, since T_j after i steps counts at most width+i sites. Set V_k to zero on the empty list, which is never queried by the transition. This supplies finite-row certificates for every L≤L_k. When 2p²≥1 these rates are unbounded and give the entire drift condition for those biases. For 0<p<1/√2 the displayed rates stay bounded.

There is a simpler, stronger family of certificates for every p>1/2. Put C_T(l)=Σ_{a∈l} min(a,T) and take integer T≥1. At an interior site the head contribution alone gives

    E[min(child,2T)] ≥ p (min(a,T)+min(b,T)).

The two fixed endpoints compensate for the two missing parent terms because each endpoint is 1. Consequently P C_(2T)≥2p C_T on all nonempty admissible rows. Start with V₀=0 and define V_(m+1)=C_(2^(m+2))+(2p)V_m. Direct telescoping gives

    P V_m − V_m ≥ (2p)^m C_2 − C_(2^(m+1)).

Since row mass dominates the last clipped sum and C₂≥2H, this gives rate 2(2p)^m. Every V_m is a finite nonnegative linear combination of bounded functions of individual entries, hence is bounded by a constant times row width. The rates tend to infinity for p>1/2.

## Joint residues along a fixed horizontal window

The same sign argument extends to every fixed number d of consecutive sites. For each pattern of residues in {0,2}^d, the expected fraction of eligible starting sites in T_N displaying that pattern tends to 2^(−d). Here the starting site and every other site in the window must lie in the same row. The following is a paper extension of the single-site Lean theorem.

For a polynomial F over the field of two elements let wt(F) count its nonzero coefficients. If its order of vanishing at x=1 is exactly s, then wt(F)≥w(s), where w(s)=2^popcount(s). To prove this, write F(x)=A(x²)+xB(x²)=(A+B)(x²)+(1+x)B(x²). The two summands on the right have orders of different parity whenever both are nonzero, so the order of their sum is the smaller one. Assign infinite order to the zero polynomial. If s=2t>0, then A+B has order t, and wt(A)+wt(B)≥wt(A+B)≥w(t). If s=2t+1, then B has order t and A+B has strictly larger order, so A also has order t. Thus wt(A)+wt(B)≥2w(t). The base case s=0 follows from F being nonzero. This proves the claim by induction, using the two doubling identities for w.

For a nonempty subset of the d sites, form the polynomial G(x) whose exponents are the column offsets of those sites. Let a be its order at x=1. In a single inverted hole at depth r, the product of the selected signs involves independent seed signs with exponents given modulo two by (1+x)^r G(x). Conditioning on the past and discarding even exponents bounds its absolute expected value by q raised to wt((1+x)^r G(x)), hence by q^w(r+a). This argument applies whenever the whole window lies in that row of the hole. For fixed a, choose c with a<2^c. Then the sum over 0≤r<2^k of q^w(r+a) is bounded by the sum over 0≤u<2^(k+c+1), hence by (1+q)^(k+c+1). The same dyadic recurrence as in the single-site proof applies with a fixed multiplicative constant.

Windows crossing piece boundaries do not affect the limit. The recursive partition consists of 3^m odd singletons and holes of side 2^k with multiplicity 3^(m−1−k) for 0≤k<m. For each row segment of a hole, at most d−1 starting sites belong to that segment but extend beyond its right end. Discarding all singleton starts as well costs at most 3^m+(d−1)Σ_{k<m}3^(m−1−k)2^k=O_d(3^m) sites. All remaining starts are inside a single even-row segment of a hole. This proves that each nonempty sign product has prefix mean tending to zero in absolute value, also for arbitrary N by dyadic enclosure. Expanding the product of the d indicators (1±χ)/2 now gives probability 2^(−d) for each sign pattern. Windows containing an odd entry have vanishing density by the singleton count. Removing the incomplete windows along the triangle's outer edge costs O_d(N) sites.

This improves the first-moment estimate by detecting strictly positive tail contributions at entries divisible by four. At three consecutive sites of residue 2, write the values as a,b,c. Their two immediate children Y,Z are both divisible by four. Conditional on the three parents, the two possible values of Y differ by 2 min(a,b)≥4. The coin determining Z is independent of the coin determining Y. For each fixed Z, the triangle inequality gives E[|Y−Z| given the past and Z]≥4 min(p,1−p). The tail value at the site below Y,Z is divisible by four, so its contribution to the earlier lower bound 1−χ(|Y−Z|) was zero. The extra contribution therefore adds to that bound. The ordered triple has limiting density 1/8; the translation from these triples to their grandchildren is injective and costs only two boundary rows. Thus the asymptotic tail contribution per interior site is at least 1+min(p,1−p)/2. The same affine recurrence for the mean gives

    liminf M_N ≥ (1−p)(1+p/2)/(1−2p)       for 0<p<1/2.

The Lean development in this directory verifies the single-site lower bound and the higher-moment theorem. This last strengthening uses the joint-window argument above.
