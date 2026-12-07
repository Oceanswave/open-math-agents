import ComplementBand5521x691
import ComplementBand5521x1715
import ComplementBand5521x2739
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5521to24051 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5529≤q) (hi : q<24057) : ExcludesPrime (5521*q) := by
  by_cases l5529 : q<13721
  · exact exclusion5521x691 prime mod (by omega) l5529
  by_cases l13721 : q<21913
  · exact exclusion5521x1715 prime mod (by omega) l13721
  exact exclusion5521x2739 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
