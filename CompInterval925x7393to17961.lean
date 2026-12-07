import ComplementBand7393x925
import ComplementBand7393x1949
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7393to17961 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7401≤q) (hi : q<17969) : ExcludesPrime (7393*q) := by
  by_cases l7401 : q<15593
  · exact exclusion7393x925 prime mod (by omega) l7401
  exact exclusion7393x1949 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
