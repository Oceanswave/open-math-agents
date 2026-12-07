import ComplementBand7793x975
import ComplementBand7793x1999
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7793to17039 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7801≤q) (hi : q<17041) : ExcludesPrime (7793*q) := by
  by_cases l7801 : q<15993
  · exact exclusion7793x975 prime mod (by omega) l7801
  exact exclusion7793x1999 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
