import ComplementBand7193x900
import ComplementBand7193x1924
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7193to18460 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7201≤q) (hi : q<18465) : ExcludesPrime (7193*q) := by
  by_cases l7201 : q<15393
  · exact exclusion7193x900 prime mod (by omega) l7201
  exact exclusion7193x1924 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
