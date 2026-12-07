import ComplementBand457x416
import ComplementBand457x1440
import ComplementBand457x2464
import ComplementBand457x3488
import ComplementBand457x4512
import ComplementBand457x5536
import ComplementBand457x6560
import ComplementBand457x7584
import ComplementBand457x8608
import ComplementBand457x9632
import ComplementBand457x10656
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through457to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 3329≤q) (hi : q<89441) : ExcludesPrime (457*q) := by
  by_cases l3329 : q<11521
  · exact exclusion457x416 prime mod (by omega) l3329
  by_cases l11521 : q<19713
  · exact exclusion457x1440 prime mod (by omega) l11521
  by_cases l19713 : q<27905
  · exact exclusion457x2464 prime mod (by omega) l19713
  by_cases l27905 : q<36097
  · exact exclusion457x3488 prime mod (by omega) l27905
  by_cases l36097 : q<44289
  · exact exclusion457x4512 prime mod (by omega) l36097
  by_cases l44289 : q<52481
  · exact exclusion457x5536 prime mod (by omega) l44289
  by_cases l52481 : q<60673
  · exact exclusion457x6560 prime mod (by omega) l52481
  by_cases l60673 : q<68865
  · exact exclusion457x7584 prime mod (by omega) l60673
  by_cases l68865 : q<77057
  · exact exclusion457x8608 prime mod (by omega) l68865
  by_cases l77057 : q<85249
  · exact exclusion457x9632 prime mod (by omega) l77057
  exact exclusion457x10656 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
