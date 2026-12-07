import ComplementBand1097x174
import ComplementBand1097x1198
import ComplementBand1097x2222
import ComplementBand1097x3246
import ComplementBand1097x4270
import ComplementBand1097x5294
import ComplementBand1097x6318
import ComplementBand1097x7342
import ComplementBand1097x8366
import ComplementBand1097x9390
import ComplementBand1097x10414
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1097to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1393≤q) (hi : q<89441) : ExcludesPrime (1097*q) := by
  by_cases l1393 : q<9585
  · exact exclusion1097x174 prime mod (by omega) l1393
  by_cases l9585 : q<17777
  · exact exclusion1097x1198 prime mod (by omega) l9585
  by_cases l17777 : q<25969
  · exact exclusion1097x2222 prime mod (by omega) l17777
  by_cases l25969 : q<34161
  · exact exclusion1097x3246 prime mod (by omega) l25969
  by_cases l34161 : q<42353
  · exact exclusion1097x4270 prime mod (by omega) l34161
  by_cases l42353 : q<50545
  · exact exclusion1097x5294 prime mod (by omega) l42353
  by_cases l50545 : q<58737
  · exact exclusion1097x6318 prime mod (by omega) l50545
  by_cases l58737 : q<66929
  · exact exclusion1097x7342 prime mod (by omega) l58737
  by_cases l66929 : q<75121
  · exact exclusion1097x8366 prime mod (by omega) l66929
  by_cases l75121 : q<83313
  · exact exclusion1097x9390 prime mod (by omega) l75121
  exact exclusion1097x10414 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
