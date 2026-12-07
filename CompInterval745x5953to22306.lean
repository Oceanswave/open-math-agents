import ComplementBand5953x745
import ComplementBand5953x1769
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5953to22306 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5961≤q) (hi : q<22313) : ExcludesPrime (5953*q) := by
  by_cases l5961 : q<14153
  · exact exclusion5953x745 prime mod (by omega) l5961
  exact exclusion5953x1769 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
