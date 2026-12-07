import ComplementBand1873x235
import ComplementBand1873x1259
import ComplementBand1873x2283
import ComplementBand1873x3307
import ComplementBand1873x4331
import ComplementBand1873x5355
import ComplementBand1873x6379
import ComplementBand1873x7403
import ComplementBand1873x8427
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through1873to70895 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 1881≤q) (hi : q<70897) : ExcludesPrime (1873*q) := by
  by_cases l1881 : q<10073
  · exact exclusion1873x235 prime mod (by omega) l1881
  by_cases l10073 : q<18265
  · exact exclusion1873x1259 prime mod (by omega) l10073
  by_cases l18265 : q<26457
  · exact exclusion1873x2283 prime mod (by omega) l18265
  by_cases l26457 : q<34649
  · exact exclusion1873x3307 prime mod (by omega) l26457
  by_cases l34649 : q<42841
  · exact exclusion1873x4331 prime mod (by omega) l34649
  by_cases l42841 : q<51033
  · exact exclusion1873x5355 prime mod (by omega) l42841
  by_cases l51033 : q<59225
  · exact exclusion1873x6379 prime mod (by omega) l51033
  by_cases l59225 : q<67417
  · exact exclusion1873x7403 prime mod (by omega) l59225
  exact exclusion1873x8427 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
