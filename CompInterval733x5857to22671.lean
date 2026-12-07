import ComplementBand5857x733
import ComplementBand5857x1757
import ComplementBand5857x2781
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5857to22671 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5865≤q) (hi : q<22673) : ExcludesPrime (5857*q) := by
  by_cases l5865 : q<14057
  · exact exclusion5857x733 prime mod (by omega) l5865
  by_cases l14057 : q<22249
  · exact exclusion5857x1757 prime mod (by omega) l14057
  exact exclusion5857x2781 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
