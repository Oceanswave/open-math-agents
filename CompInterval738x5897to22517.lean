import ComplementBand5897x738
import ComplementBand5897x1762
import ComplementBand5897x2786
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5897to22517 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5905≤q) (hi : q<22521) : ExcludesPrime (5897*q) := by
  by_cases l5905 : q<14097
  · exact exclusion5897x738 prime mod (by omega) l5905
  by_cases l14097 : q<22289
  · exact exclusion5897x1762 prime mod (by omega) l14097
  exact exclusion5897x2786 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
