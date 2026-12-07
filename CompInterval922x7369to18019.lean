import ComplementBand7369x922
import ComplementBand7369x1946
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7369to18019 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7377≤q) (hi : q<18025) : ExcludesPrime (7369*q) := by
  by_cases l7377 : q<15569
  · exact exclusion7369x922 prime mod (by omega) l7377
  exact exclusion7369x1946 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
