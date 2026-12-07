import ComplementBand1889x237
import ComplementBand1889x1261
import ComplementBand1889x2285
import ComplementBand1889x3309
import ComplementBand1889x4333
import ComplementBand1889x5357
import ComplementBand1889x6381
import ComplementBand1889x7405
import ComplementBand1889x8429
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1889to70295 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1897≤q) (hi : q<70297) : ExcludesPrime (1889*q) := by
  by_cases l1897 : q<10089
  · exact exclusion1889x237 prime mod (by omega) l1897
  by_cases l10089 : q<18281
  · exact exclusion1889x1261 prime mod (by omega) l10089
  by_cases l18281 : q<26473
  · exact exclusion1889x2285 prime mod (by omega) l18281
  by_cases l26473 : q<34665
  · exact exclusion1889x3309 prime mod (by omega) l26473
  by_cases l34665 : q<42857
  · exact exclusion1889x4333 prime mod (by omega) l34665
  by_cases l42857 : q<51049
  · exact exclusion1889x5357 prime mod (by omega) l42857
  by_cases l51049 : q<59241
  · exact exclusion1889x6381 prime mod (by omega) l51049
  by_cases l59241 : q<67433
  · exact exclusion1889x7405 prime mod (by omega) l59241
  exact exclusion1889x8429 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
