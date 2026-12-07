import ComplementBand7001x876
import ComplementBand7001x1900
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7001to18966 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7009≤q) (hi : q<18969) : ExcludesPrime (7001*q) := by
  by_cases l7009 : q<15201
  · exact exclusion7001x876 prime mod (by omega) l7009
  exact exclusion7001x1900 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
