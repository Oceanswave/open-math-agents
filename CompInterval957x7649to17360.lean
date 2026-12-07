import ComplementBand7649x957
import ComplementBand7649x1981
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7649to17360 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7657≤q) (hi : q<17361) : ExcludesPrime (7649*q) := by
  by_cases l7657 : q<15849
  · exact exclusion7649x957 prime mod (by omega) l7657
  exact exclusion7649x1981 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
