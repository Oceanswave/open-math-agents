import ComplementBand1217x157
import ComplementBand1217x1181
import ComplementBand1217x2205
import ComplementBand1217x3229
import ComplementBand1217x4253
import ComplementBand1217x5277
import ComplementBand1217x6301
import ComplementBand1217x7325
import ComplementBand1217x8349
import ComplementBand1217x9373
import ComplementBand1217x10397
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1217to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1257≤q) (hi : q<89441) : ExcludesPrime (1217*q) := by
  by_cases l1257 : q<9449
  · exact exclusion1217x157 prime mod (by omega) l1257
  by_cases l9449 : q<17641
  · exact exclusion1217x1181 prime mod (by omega) l9449
  by_cases l17641 : q<25833
  · exact exclusion1217x2205 prime mod (by omega) l17641
  by_cases l25833 : q<34025
  · exact exclusion1217x3229 prime mod (by omega) l25833
  by_cases l34025 : q<42217
  · exact exclusion1217x4253 prime mod (by omega) l34025
  by_cases l42217 : q<50409
  · exact exclusion1217x5277 prime mod (by omega) l42217
  by_cases l50409 : q<58601
  · exact exclusion1217x6301 prime mod (by omega) l50409
  by_cases l58601 : q<66793
  · exact exclusion1217x7325 prime mod (by omega) l58601
  by_cases l66793 : q<74985
  · exact exclusion1217x8349 prime mod (by omega) l66793
  by_cases l74985 : q<83177
  · exact exclusion1217x9373 prime mod (by omega) l74985
  exact exclusion1217x10397 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
