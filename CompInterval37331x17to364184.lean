import ComplementBand17x37331
import ComplementBand17x38355
import ComplementBand17x39379
import ComplementBand17x40403
import ComplementBand17x41427
import ComplementBand17x42451
import ComplementBand17x43475
import ComplementBand17x44499
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to364184 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 298649≤q) (hi : q<364185) : ExcludesPrime (17*q) := by
  by_cases l298649 : q<306841
  · exact exclusion17x37331 prime mod (by omega) l298649
  by_cases l306841 : q<315033
  · exact exclusion17x38355 prime mod (by omega) l306841
  by_cases l315033 : q<323225
  · exact exclusion17x39379 prime mod (by omega) l315033
  by_cases l323225 : q<331417
  · exact exclusion17x40403 prime mod (by omega) l323225
  by_cases l331417 : q<339609
  · exact exclusion17x41427 prime mod (by omega) l331417
  by_cases l339609 : q<347801
  · exact exclusion17x42451 prime mod (by omega) l339609
  by_cases l347801 : q<355993
  · exact exclusion17x43475 prime mod (by omega) l347801
  exact exclusion17x44499 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
