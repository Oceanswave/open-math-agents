import ComplementBand7561x946
import ComplementBand7561x1970
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7561to17562 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7569≤q) (hi : q<17569) : ExcludesPrime (7561*q) := by
  by_cases l7569 : q<15761
  · exact exclusion7561x946 prime mod (by omega) l7569
  exact exclusion7561x1970 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
