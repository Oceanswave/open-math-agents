import ComplementBand7417x928
import ComplementBand7417x1952
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7417to17903 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7425≤q) (hi : q<17905) : ExcludesPrime (7417*q) := by
  by_cases l7425 : q<15617
  · exact exclusion7417x928 prime mod (by omega) l7425
  exact exclusion7417x1952 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
