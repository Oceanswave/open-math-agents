import ComplementBand1481x186
import ComplementBand1481x1210
import ComplementBand1481x2234
import ComplementBand1481x3258
import ComplementBand1481x4282
import ComplementBand1481x5306
import ComplementBand1481x6330
import ComplementBand1481x7354
import ComplementBand1481x8378
import ComplementBand1481x9402
import ComplementBand1481x10426
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1481to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1489≤q) (hi : q<89441) : ExcludesPrime (1481*q) := by
  by_cases l1489 : q<9681
  · exact exclusion1481x186 prime mod (by omega) l1489
  by_cases l9681 : q<17873
  · exact exclusion1481x1210 prime mod (by omega) l9681
  by_cases l17873 : q<26065
  · exact exclusion1481x2234 prime mod (by omega) l17873
  by_cases l26065 : q<34257
  · exact exclusion1481x3258 prime mod (by omega) l26065
  by_cases l34257 : q<42449
  · exact exclusion1481x4282 prime mod (by omega) l34257
  by_cases l42449 : q<50641
  · exact exclusion1481x5306 prime mod (by omega) l42449
  by_cases l50641 : q<58833
  · exact exclusion1481x6330 prime mod (by omega) l50641
  by_cases l58833 : q<67025
  · exact exclusion1481x7354 prime mod (by omega) l58833
  by_cases l67025 : q<75217
  · exact exclusion1481x8378 prime mod (by omega) l67025
  by_cases l75217 : q<83409
  · exact exclusion1481x9402 prime mod (by omega) l75217
  exact exclusion1481x10426 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
