import ComplementBand7873x985
import ComplementBand7873x2009
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7873to16866 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7881≤q) (hi : q<16873) : ExcludesPrime (7873*q) := by
  by_cases l7881 : q<16073
  · exact exclusion7873x985 prime mod (by omega) l7881
  exact exclusion7873x2009 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
