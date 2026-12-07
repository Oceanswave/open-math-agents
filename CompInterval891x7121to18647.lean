import ComplementBand7121x891
import ComplementBand7121x1915
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7121to18647 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7129≤q) (hi : q<18649) : ExcludesPrime (7121*q) := by
  by_cases l7129 : q<15321
  · exact exclusion7121x891 prime mod (by omega) l7129
  exact exclusion7121x1915 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
