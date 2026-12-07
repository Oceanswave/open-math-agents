import ComplementBand1009x189
import ComplementBand1009x1213
import ComplementBand1009x2237
import ComplementBand1009x3261
import ComplementBand1009x4285
import ComplementBand1009x5309
import ComplementBand1009x6333
import ComplementBand1009x7357
import ComplementBand1009x8381
import ComplementBand1009x9405
import ComplementBand1009x10429
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1009to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1513≤q) (hi : q<89441) : ExcludesPrime (1009*q) := by
  by_cases l1513 : q<9705
  · exact exclusion1009x189 prime mod (by omega) l1513
  by_cases l9705 : q<17897
  · exact exclusion1009x1213 prime mod (by omega) l9705
  by_cases l17897 : q<26089
  · exact exclusion1009x2237 prime mod (by omega) l17897
  by_cases l26089 : q<34281
  · exact exclusion1009x3261 prime mod (by omega) l26089
  by_cases l34281 : q<42473
  · exact exclusion1009x4285 prime mod (by omega) l34281
  by_cases l42473 : q<50665
  · exact exclusion1009x5309 prime mod (by omega) l42473
  by_cases l50665 : q<58857
  · exact exclusion1009x6333 prime mod (by omega) l50665
  by_cases l58857 : q<67049
  · exact exclusion1009x7357 prime mod (by omega) l58857
  by_cases l67049 : q<75241
  · exact exclusion1009x8381 prime mod (by omega) l67049
  by_cases l75241 : q<83433
  · exact exclusion1009x9405 prime mod (by omega) l75241
  exact exclusion1009x10429 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
