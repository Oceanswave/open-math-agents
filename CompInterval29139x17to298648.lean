import ComplementBand17x29139
import ComplementBand17x30163
import ComplementBand17x31187
import ComplementBand17x32211
import ComplementBand17x33235
import ComplementBand17x34259
import ComplementBand17x35283
import ComplementBand17x36307
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through17to298648 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 233113≤q) (hi : q<298649) : ExcludesPrime (17*q) := by
  by_cases l233113 : q<241305
  · exact exclusion17x29139 prime mod (by omega) l233113
  by_cases l241305 : q<249497
  · exact exclusion17x30163 prime mod (by omega) l241305
  by_cases l249497 : q<257689
  · exact exclusion17x31187 prime mod (by omega) l249497
  by_cases l257689 : q<265881
  · exact exclusion17x32211 prime mod (by omega) l257689
  by_cases l265881 : q<274073
  · exact exclusion17x33235 prime mod (by omega) l265881
  by_cases l274073 : q<282265
  · exact exclusion17x34259 prime mod (by omega) l274073
  by_cases l282265 : q<290457
  · exact exclusion17x35283 prime mod (by omega) l282265
  exact exclusion17x36307 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
