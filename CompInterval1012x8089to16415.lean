import ComplementBand8089x1012
import ComplementBand8089x2036
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through8089to16415 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 8097≤q) (hi : q<16417) : ExcludesPrime (8089*q) := by
  by_cases l8097 : q<16289
  · exact exclusion8089x1012 prime mod (by omega) l8097
  exact exclusion8089x2036 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
