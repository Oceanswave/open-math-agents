import ComplementBand1249x157
import ComplementBand1249x1181
import ComplementBand1249x2205
import ComplementBand1249x3229
import ComplementBand1249x4253
import ComplementBand1249x5277
import ComplementBand1249x6301
import ComplementBand1249x7325
import ComplementBand1249x8349
import ComplementBand1249x9373
import ComplementBand1249x10397
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1249to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1257≤q) (hi : q<89441) : ExcludesPrime (1249*q) := by
  by_cases l1257 : q<9449
  · exact exclusion1249x157 prime mod (by omega) l1257
  by_cases l9449 : q<17641
  · exact exclusion1249x1181 prime mod (by omega) l9449
  by_cases l17641 : q<25833
  · exact exclusion1249x2205 prime mod (by omega) l17641
  by_cases l25833 : q<34025
  · exact exclusion1249x3229 prime mod (by omega) l25833
  by_cases l34025 : q<42217
  · exact exclusion1249x4253 prime mod (by omega) l34025
  by_cases l42217 : q<50409
  · exact exclusion1249x5277 prime mod (by omega) l42217
  by_cases l50409 : q<58601
  · exact exclusion1249x6301 prime mod (by omega) l50409
  by_cases l58601 : q<66793
  · exact exclusion1249x7325 prime mod (by omega) l58601
  by_cases l66793 : q<74985
  · exact exclusion1249x8349 prime mod (by omega) l66793
  by_cases l74985 : q<83177
  · exact exclusion1249x9373 prime mod (by omega) l74985
  exact exclusion1249x10397 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
