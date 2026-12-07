import ComplementBand5417x678
import ComplementBand5417x1702
import ComplementBand5417x2726
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through5417to24513 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 5425≤q) (hi : q<24521) : ExcludesPrime (5417*q) := by
  by_cases l5425 : q<13617
  · exact exclusion5417x678 prime mod (by omega) l5425
  by_cases l13617 : q<21809
  · exact exclusion5417x1702 prime mod (by omega) l13617
  exact exclusion5417x2726 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
