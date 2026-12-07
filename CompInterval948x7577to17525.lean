import ComplementBand7577x948
import ComplementBand7577x1972
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7577to17525 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7585≤q) (hi : q<17529) : ExcludesPrime (7577*q) := by
  by_cases l7585 : q<15777
  · exact exclusion7577x948 prime mod (by omega) l7585
  exact exclusion7577x1972 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
