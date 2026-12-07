import ComplementBand929x205
import ComplementBand929x1229
import ComplementBand929x2253
import ComplementBand929x3277
import ComplementBand929x4301
import ComplementBand929x5325
import ComplementBand929x6349
import ComplementBand929x7373
import ComplementBand929x8397
import ComplementBand929x9421
import ComplementBand929x10445
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through929to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1641≤q) (hi : q<89441) : ExcludesPrime (929*q) := by
  by_cases l1641 : q<9833
  · exact exclusion929x205 prime mod (by omega) l1641
  by_cases l9833 : q<18025
  · exact exclusion929x1229 prime mod (by omega) l9833
  by_cases l18025 : q<26217
  · exact exclusion929x2253 prime mod (by omega) l18025
  by_cases l26217 : q<34409
  · exact exclusion929x3277 prime mod (by omega) l26217
  by_cases l34409 : q<42601
  · exact exclusion929x4301 prime mod (by omega) l34409
  by_cases l42601 : q<50793
  · exact exclusion929x5325 prime mod (by omega) l42601
  by_cases l50793 : q<58985
  · exact exclusion929x6349 prime mod (by omega) l50793
  by_cases l58985 : q<67177
  · exact exclusion929x7373 prime mod (by omega) l58985
  by_cases l67177 : q<75369
  · exact exclusion929x8397 prime mod (by omega) l67177
  by_cases l75369 : q<83561
  · exact exclusion929x9421 prime mod (by omega) l75369
  exact exclusion929x10445 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
