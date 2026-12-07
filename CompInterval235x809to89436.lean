import ComplementBand809x235
import ComplementBand809x1259
import ComplementBand809x2283
import ComplementBand809x3307
import ComplementBand809x4331
import ComplementBand809x5355
import ComplementBand809x6379
import ComplementBand809x7403
import ComplementBand809x8427
import ComplementBand809x9451
import ComplementBand809x10475
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through809to89436 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1881≤q) (hi : q<89441) : ExcludesPrime (809*q) := by
  by_cases l1881 : q<10073
  · exact exclusion809x235 prime mod (by omega) l1881
  by_cases l10073 : q<18265
  · exact exclusion809x1259 prime mod (by omega) l10073
  by_cases l18265 : q<26457
  · exact exclusion809x2283 prime mod (by omega) l18265
  by_cases l26457 : q<34649
  · exact exclusion809x3307 prime mod (by omega) l26457
  by_cases l34649 : q<42841
  · exact exclusion809x4331 prime mod (by omega) l34649
  by_cases l42841 : q<51033
  · exact exclusion809x5355 prime mod (by omega) l42841
  by_cases l51033 : q<59225
  · exact exclusion809x6379 prime mod (by omega) l51033
  by_cases l59225 : q<67417
  · exact exclusion809x7403 prime mod (by omega) l59225
  by_cases l67417 : q<75609
  · exact exclusion809x8427 prime mod (by omega) l67417
  by_cases l75609 : q<83801
  · exact exclusion809x9451 prime mod (by omega) l75609
  exact exclusion809x10475 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
