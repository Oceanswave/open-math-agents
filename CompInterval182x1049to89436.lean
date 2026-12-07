import ComplementBand1049x182
import ComplementBand1049x1206
import ComplementBand1049x2230
import ComplementBand1049x3254
import ComplementBand1049x4278
import ComplementBand1049x5302
import ComplementBand1049x6326
import ComplementBand1049x7350
import ComplementBand1049x8374
import ComplementBand1049x9398
import ComplementBand1049x10422
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1049to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1457≤q) (hi : q<89441) : ExcludesPrime (1049*q) := by
  by_cases l1457 : q<9649
  · exact exclusion1049x182 prime mod (by omega) l1457
  by_cases l9649 : q<17841
  · exact exclusion1049x1206 prime mod (by omega) l9649
  by_cases l17841 : q<26033
  · exact exclusion1049x2230 prime mod (by omega) l17841
  by_cases l26033 : q<34225
  · exact exclusion1049x3254 prime mod (by omega) l26033
  by_cases l34225 : q<42417
  · exact exclusion1049x4278 prime mod (by omega) l34225
  by_cases l42417 : q<50609
  · exact exclusion1049x5302 prime mod (by omega) l42417
  by_cases l50609 : q<58801
  · exact exclusion1049x6326 prime mod (by omega) l50609
  by_cases l58801 : q<66993
  · exact exclusion1049x7350 prime mod (by omega) l58801
  by_cases l66993 : q<75185
  · exact exclusion1049x8374 prime mod (by omega) l66993
  by_cases l75185 : q<83377
  · exact exclusion1049x9398 prime mod (by omega) l75185
  exact exclusion1049x10422 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
