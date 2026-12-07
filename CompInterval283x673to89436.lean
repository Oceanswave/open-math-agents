import ComplementBand673x283
import ComplementBand673x1307
import ComplementBand673x2331
import ComplementBand673x3355
import ComplementBand673x4379
import ComplementBand673x5403
import ComplementBand673x6427
import ComplementBand673x7451
import ComplementBand673x8475
import ComplementBand673x9499
import ComplementBand673x10523
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through673to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 2265≤q) (hi : q<89441) : ExcludesPrime (673*q) := by
  by_cases l2265 : q<10457
  · exact exclusion673x283 prime mod (by omega) l2265
  by_cases l10457 : q<18649
  · exact exclusion673x1307 prime mod (by omega) l10457
  by_cases l18649 : q<26841
  · exact exclusion673x2331 prime mod (by omega) l18649
  by_cases l26841 : q<35033
  · exact exclusion673x3355 prime mod (by omega) l26841
  by_cases l35033 : q<43225
  · exact exclusion673x4379 prime mod (by omega) l35033
  by_cases l43225 : q<51417
  · exact exclusion673x5403 prime mod (by omega) l43225
  by_cases l51417 : q<59609
  · exact exclusion673x6427 prime mod (by omega) l51417
  by_cases l59609 : q<67801
  · exact exclusion673x7451 prime mod (by omega) l59609
  by_cases l67801 : q<75993
  · exact exclusion673x8475 prime mod (by omega) l67801
  by_cases l75993 : q<84185
  · exact exclusion673x9499 prime mod (by omega) l75993
  exact exclusion673x10523 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
