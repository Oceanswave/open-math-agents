import ComplementBand5881x736
import ComplementBand5881x1760
import ComplementBand5881x2784
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5881to22579 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5889≤q) (hi : q<22585) : ExcludesPrime (5881*q) := by
  by_cases l5889 : q<14081
  · exact exclusion5881x736 prime mod (by omega) l5889
  by_cases l14081 : q<22273
  · exact exclusion5881x1760 prime mod (by omega) l14081
  exact exclusion5881x2784 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
