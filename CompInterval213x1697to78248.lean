import ComplementBand1697x213
import ComplementBand1697x1237
import ComplementBand1697x2261
import ComplementBand1697x3285
import ComplementBand1697x4309
import ComplementBand1697x5333
import ComplementBand1697x6357
import ComplementBand1697x7381
import ComplementBand1697x8405
import ComplementBand1697x9429
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1697to78248 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1705≤q) (hi : q<78249) : ExcludesPrime (1697*q) := by
  by_cases l1705 : q<9897
  · exact exclusion1697x213 prime mod (by omega) l1705
  by_cases l9897 : q<18089
  · exact exclusion1697x1237 prime mod (by omega) l9897
  by_cases l18089 : q<26281
  · exact exclusion1697x2261 prime mod (by omega) l18089
  by_cases l26281 : q<34473
  · exact exclusion1697x3285 prime mod (by omega) l26281
  by_cases l34473 : q<42665
  · exact exclusion1697x4309 prime mod (by omega) l34473
  by_cases l42665 : q<50857
  · exact exclusion1697x5333 prime mod (by omega) l42665
  by_cases l50857 : q<59049
  · exact exclusion1697x6357 prime mod (by omega) l50857
  by_cases l59049 : q<67241
  · exact exclusion1697x7381 prime mod (by omega) l59049
  by_cases l67241 : q<75433
  · exact exclusion1697x8405 prime mod (by omega) l67241
  exact exclusion1697x9429 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
