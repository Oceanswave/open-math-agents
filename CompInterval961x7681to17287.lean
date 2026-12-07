import ComplementBand7681x961
import ComplementBand7681x1985
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7681to17287 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7689≤q) (hi : q<17289) : ExcludesPrime (7681*q) := by
  by_cases l7689 : q<15881
  · exact exclusion7681x961 prime mod (by omega) l7689
  exact exclusion7681x1985 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
