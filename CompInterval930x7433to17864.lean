import ComplementBand7433x930
import ComplementBand7433x1954
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7433to17864 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7441≤q) (hi : q<17865) : ExcludesPrime (7433*q) := by
  by_cases l7441 : q<15633
  · exact exclusion7433x930 prime mod (by omega) l7441
  exact exclusion7433x1954 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
