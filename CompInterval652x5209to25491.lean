import ComplementBand5209x652
import ComplementBand5209x1676
import ComplementBand5209x2700
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5209to25491 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5217≤q) (hi : q<25497) : ExcludesPrime (5209*q) := by
  by_cases l5217 : q<13409
  · exact exclusion5209x652 prime mod (by omega) l5217
  by_cases l13409 : q<21601
  · exact exclusion5209x1676 prime mod (by omega) l13409
  exact exclusion5209x2700 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
