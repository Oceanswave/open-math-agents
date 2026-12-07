import ComplementBand7937x993
import ComplementBand7937x2017
namespace PowerfulEuclid.PrimeFactorBound.SmallComplement
theorem through7937to16730 {q : ℕ} (prime : q.Prime) (mod : q%8=1) (lo : 7945≤q) (hi : q<16737) : ExcludesPrime (7937*q) := by
  by_cases l7945 : q<16137
  · exact exclusion7937x993 prime mod (by omega) l7945
  exact exclusion7937x2017 prime mod (by omega) hi
end PowerfulEuclid.PrimeFactorBound.SmallComplement
