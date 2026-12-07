import ComplementBand1297x163
import ComplementBand1297x1187
import ComplementBand1297x2211
import ComplementBand1297x3235
import ComplementBand1297x4259
import ComplementBand1297x5283
import ComplementBand1297x6307
import ComplementBand1297x7331
import ComplementBand1297x8355
import ComplementBand1297x9379
import ComplementBand1297x10403
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1297to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1305≤q) (hi : q<89441) : ExcludesPrime (1297*q) := by
  by_cases l1305 : q<9497
  · exact exclusion1297x163 prime mod (by omega) l1305
  by_cases l9497 : q<17689
  · exact exclusion1297x1187 prime mod (by omega) l9497
  by_cases l17689 : q<25881
  · exact exclusion1297x2211 prime mod (by omega) l17689
  by_cases l25881 : q<34073
  · exact exclusion1297x3235 prime mod (by omega) l25881
  by_cases l34073 : q<42265
  · exact exclusion1297x4259 prime mod (by omega) l34073
  by_cases l42265 : q<50457
  · exact exclusion1297x5283 prime mod (by omega) l42265
  by_cases l50457 : q<58649
  · exact exclusion1297x6307 prime mod (by omega) l50457
  by_cases l58649 : q<66841
  · exact exclusion1297x7331 prime mod (by omega) l58649
  by_cases l66841 : q<75033
  · exact exclusion1297x8355 prime mod (by omega) l66841
  by_cases l75033 : q<83225
  · exact exclusion1297x9379 prime mod (by omega) l75033
  exact exclusion1297x10403 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
