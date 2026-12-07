import ComplementBand1409x177
import ComplementBand1409x1201
import ComplementBand1409x2225
import ComplementBand1409x3249
import ComplementBand1409x4273
import ComplementBand1409x5297
import ComplementBand1409x6321
import ComplementBand1409x7345
import ComplementBand1409x8369
import ComplementBand1409x9393
import ComplementBand1409x10417
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1409to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1417≤q) (hi : q<89441) : ExcludesPrime (1409*q) := by
  by_cases l1417 : q<9609
  · exact exclusion1409x177 prime mod (by omega) l1417
  by_cases l9609 : q<17801
  · exact exclusion1409x1201 prime mod (by omega) l9609
  by_cases l17801 : q<25993
  · exact exclusion1409x2225 prime mod (by omega) l17801
  by_cases l25993 : q<34185
  · exact exclusion1409x3249 prime mod (by omega) l25993
  by_cases l34185 : q<42377
  · exact exclusion1409x4273 prime mod (by omega) l34185
  by_cases l42377 : q<50569
  · exact exclusion1409x5297 prime mod (by omega) l42377
  by_cases l50569 : q<58761
  · exact exclusion1409x6321 prime mod (by omega) l50569
  by_cases l58761 : q<66953
  · exact exclusion1409x7345 prime mod (by omega) l58761
  by_cases l66953 : q<75145
  · exact exclusion1409x8369 prime mod (by omega) l66953
  by_cases l75145 : q<83337
  · exact exclusion1409x9393 prime mod (by omega) l75145
  exact exclusion1409x10417 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
