import ComplementBand7529x942
import ComplementBand7529x1966
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7529to17636 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7537≤q) (hi : q<17641) : ExcludesPrime (7529*q) := by
  by_cases l7537 : q<15729
  · exact exclusion7529x942 prime mod (by omega) l7537
  exact exclusion7529x1966 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
