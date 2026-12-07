import ComplementBand5689x712
import ComplementBand5689x1736
import ComplementBand5689x2760
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5689to23341 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5697≤q) (hi : q<23345) : ExcludesPrime (5689*q) := by
  by_cases l5697 : q<13889
  · exact exclusion5689x712 prime mod (by omega) l5697
  by_cases l13889 : q<22081
  · exact exclusion5689x1736 prime mod (by omega) l13889
  exact exclusion5689x2760 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
