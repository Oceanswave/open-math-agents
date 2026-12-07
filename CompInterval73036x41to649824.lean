import ComplementBand41x73036
import ComplementBand41x74060
import ComplementBand41x75084
import ComplementBand41x76108
import ComplementBand41x77132
import ComplementBand41x78156
import ComplementBand41x79180
import ComplementBand41x80204
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through41to649824 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 584289≤q) (hi : q<649825) : ExcludesPrime (41*q) := by
  by_cases l584289 : q<592481
  · exact exclusion41x73036 prime mod (by omega) l584289
  by_cases l592481 : q<600673
  · exact exclusion41x74060 prime mod (by omega) l592481
  by_cases l600673 : q<608865
  · exact exclusion41x75084 prime mod (by omega) l600673
  by_cases l608865 : q<617057
  · exact exclusion41x76108 prime mod (by omega) l608865
  by_cases l617057 : q<625249
  · exact exclusion41x77132 prime mod (by omega) l617057
  by_cases l625249 : q<633441
  · exact exclusion41x78156 prime mod (by omega) l625249
  by_cases l633441 : q<641633
  · exact exclusion41x79180 prime mod (by omega) l633441
  exact exclusion41x80204 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
