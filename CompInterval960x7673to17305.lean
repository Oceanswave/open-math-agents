import ComplementBand7673x960
import ComplementBand7673x1984
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7673to17305 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7681≤q) (hi : q<17313) : ExcludesPrime (7673*q) := by
  by_cases l7681 : q<15873
  · exact exclusion7673x960 prime mod (by omega) l7681
  exact exclusion7673x1984 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
