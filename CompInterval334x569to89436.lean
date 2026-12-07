import ComplementBand569x334
import ComplementBand569x1358
import ComplementBand569x2382
import ComplementBand569x3406
import ComplementBand569x4430
import ComplementBand569x5454
import ComplementBand569x6478
import ComplementBand569x7502
import ComplementBand569x8526
import ComplementBand569x9550
import ComplementBand569x10574
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through569to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2673≤q) (hi : q<89441) : ExcludesPrime (569*q) := by
  by_cases l2673 : q<10865
  · exact exclusion569x334 prime mod (by omega) l2673
  by_cases l10865 : q<19057
  · exact exclusion569x1358 prime mod (by omega) l10865
  by_cases l19057 : q<27249
  · exact exclusion569x2382 prime mod (by omega) l19057
  by_cases l27249 : q<35441
  · exact exclusion569x3406 prime mod (by omega) l27249
  by_cases l35441 : q<43633
  · exact exclusion569x4430 prime mod (by omega) l35441
  by_cases l43633 : q<51825
  · exact exclusion569x5454 prime mod (by omega) l43633
  by_cases l51825 : q<60017
  · exact exclusion569x6478 prime mod (by omega) l51825
  by_cases l60017 : q<68209
  · exact exclusion569x7502 prime mod (by omega) l60017
  by_cases l68209 : q<76401
  · exact exclusion569x8526 prime mod (by omega) l68209
  by_cases l76401 : q<84593
  · exact exclusion569x9550 prime mod (by omega) l76401
  exact exclusion569x10574 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
