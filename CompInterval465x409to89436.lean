import ComplementBand409x465
import ComplementBand409x1489
import ComplementBand409x2513
import ComplementBand409x3537
import ComplementBand409x4561
import ComplementBand409x5585
import ComplementBand409x6609
import ComplementBand409x7633
import ComplementBand409x8657
import ComplementBand409x9681
import ComplementBand409x10705
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through409to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 3721≤q) (hi : q<89441) : ExcludesPrime (409*q) := by
  by_cases l3721 : q<11913
  · exact exclusion409x465 prime mod (by omega) l3721
  by_cases l11913 : q<20105
  · exact exclusion409x1489 prime mod (by omega) l11913
  by_cases l20105 : q<28297
  · exact exclusion409x2513 prime mod (by omega) l20105
  by_cases l28297 : q<36489
  · exact exclusion409x3537 prime mod (by omega) l28297
  by_cases l36489 : q<44681
  · exact exclusion409x4561 prime mod (by omega) l36489
  by_cases l44681 : q<52873
  · exact exclusion409x5585 prime mod (by omega) l44681
  by_cases l52873 : q<61065
  · exact exclusion409x6609 prime mod (by omega) l52873
  by_cases l61065 : q<69257
  · exact exclusion409x7633 prime mod (by omega) l61065
  by_cases l69257 : q<77449
  · exact exclusion409x8657 prime mod (by omega) l69257
  by_cases l77449 : q<85641
  · exact exclusion409x9681 prime mod (by omega) l77449
  exact exclusion409x10705 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
