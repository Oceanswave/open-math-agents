import ComplementBand7457x933
import ComplementBand7457x1957
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7457to17807 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7465≤q) (hi : q<17809) : ExcludesPrime (7457*q) := by
  by_cases l7465 : q<15657
  · exact exclusion7457x933 prime mod (by omega) l7465
  exact exclusion7457x1957 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
