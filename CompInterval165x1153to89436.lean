import ComplementBand1153x165
import ComplementBand1153x1189
import ComplementBand1153x2213
import ComplementBand1153x3237
import ComplementBand1153x4261
import ComplementBand1153x5285
import ComplementBand1153x6309
import ComplementBand1153x7333
import ComplementBand1153x8357
import ComplementBand1153x9381
import ComplementBand1153x10405
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1153to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1321≤q) (hi : q<89441) : ExcludesPrime (1153*q) := by
  by_cases l1321 : q<9513
  · exact exclusion1153x165 prime mod (by omega) l1321
  by_cases l9513 : q<17705
  · exact exclusion1153x1189 prime mod (by omega) l9513
  by_cases l17705 : q<25897
  · exact exclusion1153x2213 prime mod (by omega) l17705
  by_cases l25897 : q<34089
  · exact exclusion1153x3237 prime mod (by omega) l25897
  by_cases l34089 : q<42281
  · exact exclusion1153x4261 prime mod (by omega) l34089
  by_cases l42281 : q<50473
  · exact exclusion1153x5285 prime mod (by omega) l42281
  by_cases l50473 : q<58665
  · exact exclusion1153x6309 prime mod (by omega) l50473
  by_cases l58665 : q<66857
  · exact exclusion1153x7333 prime mod (by omega) l58665
  by_cases l66857 : q<75049
  · exact exclusion1153x8357 prime mod (by omega) l66857
  by_cases l75049 : q<83241
  · exact exclusion1153x9381 prime mod (by omega) l75049
  exact exclusion1153x10405 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
