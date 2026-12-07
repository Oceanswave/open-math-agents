import ComplementBand5569x697
import ComplementBand5569x1721
import ComplementBand5569x2745
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5569to23844 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5577≤q) (hi : q<23849) : ExcludesPrime (5569*q) := by
  by_cases l5577 : q<13769
  · exact exclusion5569x697 prime mod (by omega) l5577
  by_cases l13769 : q<21961
  · exact exclusion5569x1721 prime mod (by omega) l13769
  exact exclusion5569x2745 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
