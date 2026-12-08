# A palindrome test for the words that can occur at a fixed contact

Let P(h) count the first h zeros in a word of length L, with P(0)=0. A rotation of slope α produces these counts when there is a single intercept β in [0,1) with P(h)=⌊β+hα⌋ at all positions. Such an intercept exists **if and only if** the following test passes.

1. At length h form the upper error ⌈hα⌉−hα and the lower error hα−⌊hα⌋. Test h when either error is strictly smaller than the corresponding error at every positive earlier length.
2. For each palindromic subword of a tested length h, check that its zero count differs from hα by less than one.

The equivalence holds for every real α and every integer prefix profile starting at zero. For nonbinary increments, a palindrome means the integer increments read the same in both directions. [Lean equivalence](PalindromeFactorTest.lean) · [Project checker verdict](project-forbidden-context/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.R1.H2-verdict.json)

An intercept puts all prefix discrepancies P(i)−iα in one interval of length one, open at one end. Conversely, if their spread is less than one, the largest prefix discrepancy supplies an intercept. If there is a failure, take a shortest subword whose discrepancy has absolute value at least one. All its proper subwords have discrepancy strictly between −1 and 1. In the positive case its total count is ⌈hα⌉+1, each proper nonempty prefix has its ceiling count, and h sets an upper error record. The negative case gives floor counts and a lower record. The two prefix counts at lengths i and h−i add to the total by integrality and the strict bounds on proper subwords. Consecutive differences then show that this shortest failure is a palindrome. [Intercept construction](MechanicalFactorDiscrepancy.lean) · [Palindromicity and converse record constructions](MinimalForbiddenPalindromes.lean)

## Where a first failure can occur

Suppose b/n < α < a/m are Farey neighbors with an−bm=1, α is irrational, and both endpoint errors lie between zero and one. Set H=m+n. No shortest forbidden subword can have length strictly between max(m,n) and H. At H there is exactly one forbidden integer prefix profile whose proper subwords all satisfy the discrepancy bound. Its proper nonempty prefixes are the ceilings when (a+b)/H>α and the floors otherwise. Its final count is one beyond the corresponding rounded endpoint. At small H this abstract profile can have a nonbinary increment. [Lattice proof](MechanicalFareyRecords.lean) · [Farey records](FareyForbiddenLengths.lean) · [Unique profile](FareyForbiddenProfiles.lean)

The surrounding symbols are forced. Assume every factor shorter than H in the surrounding sequence has its floor or ceiling count. At an upper forbidden occurrence, the next r symbols have exactly ⌊rα⌋ zeros for every 0<r<m. The preceding r symbols have the same count whenever those positions exist. A lower occurrence forces ⌈rα⌉ on both sides for 0<r<n. These cumulative counts determine each symbol. [Exterior context theorem](ForcedPalindromeContext.lean)

For example, the last m−r symbols of an upper forbidden word have ⌈(m−r)α⌉ = a−⌊rα⌋ zeros. Extending them to length m gives at most a zeros. The exterior length-r block must contain at least ⌊rα⌋, so these bounds coincide. The complementary rounding identity follows from the upper endpoint error bound and irrationality.

## Consequence for A048820

The project reduction replaces the existence of a common intercept near a hypothetical fixed local extremum by tests on palindromes of record lengths. The project checker accepted the reduction and the full recognition equivalence. Establishing that a sufficiently long block at the putative extremum passes these tests is the remaining geometric step in this branch. The separate question of existence of a reversed Farey edge still controls the five-fixed-points conjecture. [Native reduction](project-forbidden-context/oeis-a048820.R1.H3.R17.H1.R1.H2.R2.H1.R1.lean) · [Written geometric argument](NoFixedContact.md)

The independent program compares the test to explicit enumeration of all intercept intervals for 917,490 binary words at seven quadratic irrational slopes. It also checks 64 Farey brackets and 389 forced exterior counts with integer arithmetic. [Independent reproduction](verify_palindrome_factors.py)

