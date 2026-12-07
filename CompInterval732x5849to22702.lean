import ComplementBand5849x732
import ComplementBand5849x1756
import ComplementBand5849x2780
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5849to22702 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5857≤q) (hi : q<22705) : ExcludesPrime (5849*q) := by
  by_cases l5857 : q<14049
  · exact exclusion5849x732 prime mod (by omega) l5857
  by_cases l14049 : q<22241
  · exact exclusion5849x1756 prime mod (by omega) l14049
  exact exclusion5849x2780 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
