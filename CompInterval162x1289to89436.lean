import ComplementBand1289x162
import ComplementBand1289x1186
import ComplementBand1289x2210
import ComplementBand1289x3234
import ComplementBand1289x4258
import ComplementBand1289x5282
import ComplementBand1289x6306
import ComplementBand1289x7330
import ComplementBand1289x8354
import ComplementBand1289x9378
import ComplementBand1289x10402
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1289to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1297≤q) (hi : q<89441) : ExcludesPrime (1289*q) := by
  by_cases l1297 : q<9489
  · exact exclusion1289x162 prime mod (by omega) l1297
  by_cases l9489 : q<17681
  · exact exclusion1289x1186 prime mod (by omega) l9489
  by_cases l17681 : q<25873
  · exact exclusion1289x2210 prime mod (by omega) l17681
  by_cases l25873 : q<34065
  · exact exclusion1289x3234 prime mod (by omega) l25873
  by_cases l34065 : q<42257
  · exact exclusion1289x4258 prime mod (by omega) l34065
  by_cases l42257 : q<50449
  · exact exclusion1289x5282 prime mod (by omega) l42257
  by_cases l50449 : q<58641
  · exact exclusion1289x6306 prime mod (by omega) l50449
  by_cases l58641 : q<66833
  · exact exclusion1289x7330 prime mod (by omega) l58641
  by_cases l66833 : q<75025
  · exact exclusion1289x8354 prime mod (by omega) l66833
  by_cases l75025 : q<83217
  · exact exclusion1289x9378 prime mod (by omega) l75025
  exact exclusion1289x10402 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
